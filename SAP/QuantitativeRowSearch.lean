/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeFlush
public import SAP.GridSweep

@[expose] public section

/-!
# Exact sweep over the two rows

Each task can be rejected, placed at the floor or placed at the ceiling.
The explicit sweep allows an additional permission predicate, for example
to preserve a prescribed family of interior rectangles. Only two selected
tasks can be present at the frontier, even with no lower height bound.
-/
namespace SAP.Quantitative.Rows
open Finset DSA.Sweep Explicit

variable {ι : Type} {X : Instance ι} {a : Answer ι}

theorem Flush.distinct (h : Flush X a) {i j : ι} (hi : i ∈ a.tasks) (hj : j ∈ a.tasks)
    (hne : i ≠ j) (hm : X.Meet i j) :
    (a.addr i = 0 ∧ a.addr j ≠ 0) ∨ (a.addr i ≠ 0 ∧ a.addr j = 0) := by
  have sep := h.valid.sep i hi j hj hne hm
  by_cases h₁ : a.addr i = 0
  · refine Or.inl ⟨h₁,?_⟩
    intro h₂
    rw [h₁,h₂,Rat.cast_zero] at sep
    rcases sep with h' | h' <;> linarith [X.height_pos i,X.height_pos j]
  · refine Or.inr ⟨h₁,?_⟩
    by_contra h₂
    have hu : (a.addr i:ℝ) + X.height i = X.capacity := by
      exact_mod_cast (h.edges i hi).resolve_left h₁
    have hv : (a.addr j:ℝ) + X.height j = X.capacity := by
      exact_mod_cast (h.edges j hj).resolve_left h₂
    rcases sep with h' | h' <;> linarith [X.height_pos i,X.height_pos j]

theorem Flush.two (h : Flush X a) {s : Finset ι} {time : ℚ} (hs : s ⊆ a.tasks)
    (live : ∀ i ∈ s, X.Active i time) : s.card ≤ 2 := by
  have h₁ : (s.filter (fun i => a.addr i = 0)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi,hlo⟩ := mem_filter.mp hi
    obtain ⟨hj,hlo'⟩ := mem_filter.mp hj
    by_contra hn
    rcases h.distinct (hs hi) (hs hj) hn (X.meet_of_active (live i hi) (live j hj)) with h | h
    · exact h.2 hlo'
    · exact h.1 hlo
  have h₂ : (s.filter (fun i => ¬a.addr i = 0)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi,hlo⟩ := mem_filter.mp hi
    obtain ⟨hj,hlo'⟩ := mem_filter.mp hj
    by_contra hn
    rcases h.distinct (hs hi) (hs hj) hn (X.meet_of_active (live i hi) (live j hj)) with h | h
    · exact hlo h.1
    · exact hlo' h.2
  rw [← card_filter_add_card_filter_not (s := s) (fun i => a.addr i = 0)]
  exact Nat.add_le_add h₁ h₂

namespace Search

variable [DecidableEq ι] (X : Instance ι) (ok : ι → ℚ → Bool) (ids : List ι)

def menu := 0 :: ids.map (fun i => X.capacity - X.height i)

def accept (i : ι) (b : ℚ) : Bool :=
  ok i b && decide (b = 0 ∨ b + X.height i = X.capacity)

def optimize := Explicit.run X (menu X ids) (accept X ok) ids

omit [DecidableEq ι] in
theorem allowed {G : List ℚ} {labels : List ι}
    (h : Allowed X G (accept X ok) labels a) : Flush X a ∧
      ∀ i ∈ a.tasks, i ∈ labels ∧ ok i (a.addr i) := by
  constructor
  · refine ⟨h.1,fun i hi => ?_⟩
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (h.2 i hi).2.2).2
  · exact fun i hi => ⟨(h.2 i hi).1,(Bool.and_eq_true_iff.mp (h.2 i hi).2.2).1⟩

theorem legal : Flush X (optimize X ok ids) ∧
    ∀ i ∈ (optimize X ok ids).tasks, i ∈ ids ∧ ok i ((optimize X ok ids).addr i) :=
  allowed X ok (run_allowed X _ _ ids)

theorem maximal (hn : ids.Nodup) (h : Flush X a)
    (ha : ∀ i ∈ a.tasks, i ∈ ids ∧ ok i (a.addr i)) :
    X.value a.tasks ≤ X.value (optimize X ok ids).tasks := by
  apply run_max X (menu X ids) (accept X ok) hn
  refine ⟨h.valid,fun i hi => ⟨(ha i hi).1,?_,?_⟩⟩
  · rcases h.edges i hi with h₁ | h₂
    · exact List.mem_cons.mpr (Or.inl h₁)
    · exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨i,(ha i hi).1,(eq_sub_iff_add_eq.mpr h₂).symm⟩))
  · exact Bool.and_eq_true_iff.mpr ⟨(ha i hi).2,decide_eq_true (h.edges i hi)⟩

theorem frontier_two {seen future : List ι} (hn : ids.Nodup)
    (hs : X.arrivals ids = seen.reverse ++ future) (x : ι → ℕ)
    (hx : check X (menu X ids) (accept X ok) seen x = true) :
    ((frontier (touches X.Meet) seen future).filter (fun i => x i != 0)).length ≤ 2 := by
  cases future with
  | nil => simp [DSA.Sweep.frontier]
  | cons j future =>
    let f := (frontier (touches X.Meet) seen (j::future)).filter (fun i => x i != 0)
    have h := (check_iff _ _ _).mp hx
    have hh := X.arrivals_nodup hn
    rw [hs] at hh
    have hf : f.Nodup := List.nodup_reverse.mp (List.nodup_append.mp hh).1 |>.filter _ |>.filter _
    have sub : f.toFinset ⊆ (decode (menu X ids) seen x).tasks := by
      intro i hi
      obtain ⟨hm,ne⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
      exact (selected _).mpr ⟨(mem_frontier.mp hm).1,by simpa using ne⟩
    have act (i : ι) (hi : i ∈ f.toFinset) : X.Active i (X.start j) :=
      X.active_frontier hs (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    have bound := (allowed X ok h.allowed).1.two sub act
    rwa [List.toFinset_card_of_nodup hf] at bound

theorem trial_bound {seen future : List ι} (hn : ids.Nodup)
    (hs : X.arrivals ids = seen.reverse ++ future) :
    Explicit.trials X (menu X ids) (accept X ok) seen future ≤
      seen.length * ((1+ids.length*((menu X ids).length+1))^2 * ((menu X ids).length+1)) := by
  induction seen generalizing future with
  | nil => simp [Explicit.trials]
  | cons i seen ih =>
    have hs' : X.arrivals ids = seen.reverse ++ i :: future := by simpa using hs
    have sub : seen ⊆ ids := by
      intro j hj
      apply X.mem_arrivals.mp
      rw [hs']
      exact List.mem_append_left _ (List.mem_reverse.mpr hj)
    rw [Explicit.trials,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih hs') (Nat.mul_le_mul_right _
      (Sweep.sparse (localTest X _ _) sub (frontier_two X ok ids hn hs')))

theorem polynomial_count (hn : ids.Nodup) :
    Explicit.trials X (menu X ids) (accept X ok) (X.arrivals ids).reverse [] ≤
      ids.length * ((1+ids.length*(ids.length+2))^2 * (ids.length+2)) := by
  have ht := trial_bound X ok ids hn (seen := (X.arrivals ids).reverse) (future := []) (by simp)
  simpa only [List.length_reverse,(X.arrivals_perm ids).length_eq,menu,List.length_cons,
    List.length_map,Nat.add_assoc] using ht

end Search
end SAP.Quantitative.Rows
