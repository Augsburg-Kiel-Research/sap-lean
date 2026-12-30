/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Explicit

@[expose] public section

namespace SAP.Explicit
open DSA.Sweep
variable {ι : Type} [DecidableEq ι] (X : Instance ι) (G : List ℚ) (ok : ι → ℚ → Bool)

/-- All positions offered to the explicit sweep are rational. -/
def run (ids : List ι) : Answer ι :=
  let seen := (X.arrivals ids).reverse
  X.best ((Sweep.dp (pay X) (touches X.Meet) (check X G ok) G.length seen []).map
    (decode G seen))

omit [DecidableEq ι] in
theorem best_allowed {as : List (Answer ι)} {ids : List ι}
    (h : ∀ a ∈ as, Allowed X G ok ids a) : Allowed X G ok ids (X.best as) := by
  induction as with
  | nil => exact ⟨X.skip_valid,by simp [Instance.best,Instance.skip]⟩
  | cons a as ih =>
    rw [Instance.best,Instance.better]
    split
    · exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    · exact h a List.mem_cons_self

theorem run_allowed (ids : List ι) : Allowed X G ok ids (run X G ok ids) := by
  apply best_allowed
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have ht := ((check_iff _ _ _).mp (Sweep.sound (localTest X G ok) hx)).allowed
  exact ⟨ht.1,fun i hi =>
    ⟨X.mem_arrivals.mp (List.mem_reverse.mp (ht.2 i hi).1),(ht.2 i hi).2⟩⟩

theorem run_max {ids : List ι} (hn : ids.Nodup) {a : Answer ι} (ha : Allowed X G ok ids a) :
    X.value a.tasks ≤ X.value (run X G ok ids).tasks := by
  let seen := (X.arrivals ids).reverse
  have hs : seen.Nodup := List.nodup_reverse.mpr (X.arrivals_nodup hn)
  have hc : Allowed X G ok seen a :=
    ⟨ha.1,fun i hi => ⟨List.mem_reverse.mpr (X.mem_arrivals.mpr (ha.2 i hi).1),(ha.2 i hi).2⟩⟩
  obtain ⟨x,hx,_,hv⟩ := Sweep.complete (pay X) (localTest X G ok) hs
    ((check_iff _ _ _).mpr hc.good) []
  apply le_trans _ (X.le_best (List.mem_map.mpr ⟨x,hx,rfl⟩))
  rw [← hc.tasks,score_eq X G hs,score_eq X G hs]
  exact hv

/-- Bound the size of one frontier by load. Only the selected jobs count. -/
theorem frontier_count {ids seen future : List ι} (hn : ids.Nodup)
    (hs : X.arrivals ids = seen.reverse ++ future)
    {q : ℕ} (hbig : ∀ i ∈ ids, ∀ b, ok i b → X.capacity ≤ q * X.height i)
    (x : ι → ℕ) (hx : check X G ok seen x = true) :
    ((frontier (touches X.Meet) seen future).filter (fun i => x i != 0)).length ≤ q := by
  cases future with
  | nil => simp [frontier]
  | cons j future =>
    let f := (frontier (touches X.Meet) seen (j::future)).filter (fun i => x i != 0)
    have h := (check_iff _ _ _).mp hx
    have hh := X.arrivals_nodup hn
    rw [hs] at hh
    have hf : f.Nodup := (List.nodup_reverse.mp (List.nodup_append.mp hh).1).filter _ |>.filter _
    have sub : f.toFinset ⊆ (decode G seen x).tasks := by
      intro i hi
      obtain ⟨hm,ne⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
      exact (selected G).mpr ⟨(mem_frontier.mp hm).1,by simpa using ne⟩
    have bound : ∀ i ∈ f.toFinset, X.capacity ≤ q * X.height i := by
      intro i hi
      obtain ⟨hi',_,hok⟩ := h.allowed.2 i (sub hi)
      apply hbig i _ _ hok
      apply X.mem_arrivals.mp
      rw [hs]
      exact List.mem_append_left _ (List.mem_reverse.mpr hi')
    have act (i : ↥f.toFinset) : (X.selected f.toFinset).Active i (X.start j) :=
      X.active_frontier hs (List.mem_filter.mp (List.mem_toFinset.mp i.property)).1
    have hf' := (h.valid.restrict sub).dsa
    have sum := hf'.sum_le (X.start j) Finset.univ (fun i _ => act i) hf'.nonneg
      (fun i _ => hf'.top i)
    have hr : (f.length : ℝ) * X.capacity ≤ (q : ℝ) * X.capacity := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg q))
      rw [Finset.mul_sum]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset ↥f.toFinset))
        (f := fun _ => (X.capacity : ℝ)) (g := fun i : ↥f.toFinset => (q : ℝ) * X.height i)
        (fun i _ => by exact_mod_cast bound i i.property)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,
        List.toFinset_card_of_nodup hf,nsmul_eq_mul,Instance.selected] using this
    exact Nat.cast_le.mp (le_of_mul_le_mul_right hr (Rat.cast_pos.mpr X.cap_pos))

/-- Number of extensions tested, including all rejected moves. -/
def trials : List ι → List ι → ℕ
  | [], _ => 0
  | i :: seen, future =>
    trials seen (i :: future) +
      (Sweep.dp (pay X) (touches X.Meet) (check X G ok) G.length seen (i :: future)).length *
        (G.length + 1)

theorem trials_le {ids seen future : List ι} (hn : ids.Nodup)
    (hs : X.arrivals ids = seen.reverse ++ future)
    {q : ℕ} (hbig : ∀ i ∈ ids, ∀ b, ok i b → X.capacity ≤ q * X.height i) :
    trials X G ok seen future ≤ seen.length * ((1+ids.length * (G.length+1))^q *
      (G.length+1)) := by
  induction seen generalizing future with
  | nil => simp [trials]
  | cons i seen ih =>
    have hs' : X.arrivals ids = seen.reverse ++ i :: future := by simpa using hs
    have sub : seen ⊆ ids := by
      intro j hj
      apply X.mem_arrivals.mp
      rw [hs']
      exact List.mem_append_left _ (List.mem_reverse.mpr hj)
    rw [trials,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih hs') (Nat.mul_le_mul_right _
      (Sweep.sparse (localTest X G ok) sub (frontier_count X G ok hn hs' hbig)))

theorem run_trials {ids : List ι} (hn : ids.Nodup)
    {q : ℕ} (hbig : ∀ i ∈ ids, ∀ b, ok i b → X.capacity ≤ q * X.height i) :
    trials X G ok (X.arrivals ids).reverse [] ≤
      ids.length * ((1+ids.length * (G.length+1))^q * (G.length+1)) := by
  have ht := trials_le X G ok hn (seen := (X.arrivals ids).reverse) (future := [])
    (by simp) hbig
  rwa [List.length_reverse,(X.arrivals_perm ids).length_eq] at ht

end SAP.Explicit
