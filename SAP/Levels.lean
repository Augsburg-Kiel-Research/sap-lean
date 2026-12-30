/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Elimination

@[expose] public section

namespace SAP.Contact
open Finset
open scoped Classical
variable {α : Type} (R : α → α → Prop) (s : Finset α) (r d : α → ℕ)

structure Levels : Prop where
  slope : ∀ v ∈ s, ∀ u ∈ earlier R s r v, d u ≤ d v ∧ d v ≤ d u + 1
  parent : ∀ v ∈ s, (earlier R s r v).Nonempty →
    ∃ u ∈ earlier R s r v, d u < d v

def sameLevel (u v : α) := R u v ∧ d u = d v

variable {R s r d} {k : ℕ}

theorem Levels.step (l : Levels R s r d) (o : OrderWidth R s r k)
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (h : R i j) :
    d i ≤ d j + 1 := by
  rcases lt_trichotomy (r i) (r j) with lt|eq|gt
  · exact (l.slope j hj i (mem_filter.mpr ⟨hi,h,lt⟩)).1.trans (Nat.le_succ _)
  · rw [o.inj hi hj eq]; exact Nat.le_succ _
  · exact (l.slope i hi j (mem_filter.mpr ⟨hj,o.symm _ hi _ hj h,gt⟩)).2

theorem Levels.smaller (l : Levels R s r d) (o : OrderWidth R s r (k+1)) :
    OrderWidth (sameLevel R d) s r k := by
  have sub (v) : earlier (sameLevel R d) s r v ⊆ earlier R s r v := by
    intro i hi
    obtain ⟨a,⟨b,_⟩,c⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a,b,c⟩
  refine ⟨fun i hi j hj h => ⟨o.symm i hi j hj h.1,h.2.symm⟩,o.inj,?_,?_⟩
  · intro v hv
    by_cases ne : (earlier R s r v).Nonempty
    · obtain ⟨u,hu,lt⟩ := l.parent v hv ne
      have strict : earlier (sameLevel R d) s r v ⊂ earlier R s r v :=
        ⟨sub _,fun h => lt.ne (mem_filter.mp (h hu)).2.1.2⟩
      exact Nat.le_of_lt_succ ((card_lt_card strict).trans_le (o.bound v hv))
    · exact (card_le_card (sub v)).trans (by rw [not_nonempty_iff_eq_empty.mp ne]; simp)
  · intro v hv a ha b hb ne
    exact ⟨o.clique _ hv _ (sub _ ha) _ (sub _ hb) ne,
      (mem_filter.mp ha).2.1.2.trans (mem_filter.mp hb).2.1.2.symm⟩

theorem OrderWidth.levels (o : OrderWidth R s r k) : ∃ d, Levels R s r d := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨v,hv,mx⟩ := s.exists_max_image r ne
      obtain ⟨d,l⟩ := ih (s.erase v) (erase_ssubset hv) (o.restrict (erase_subset _ _))
      have old (u) (hu : u ∈ s) :
          earlier R (s.erase v) r u = earlier R s r u := by
        apply Subset.antisymm (earlier_sub (erase_subset _ _))
        intro i hi
        have h := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => by
          subst i; exact h.2.2.not_ge (mx u hu),h.1⟩,h.2⟩
      have ex : ∃ z, (∀ u ∈ earlier R s r v, d u ≤ z ∧ z ≤ d u+1) ∧
          ((earlier R s r v).Nonempty → ∃ u ∈ earlier R s r v, d u < z) := by
        by_cases nv : (earlier R s r v).Nonempty
        · obtain ⟨a,ha,least⟩ := (earlier R s r v).exists_min_image d nv
          refine ⟨d a + 1,?_,fun _ => ⟨a,ha,Nat.lt_succ_self _⟩⟩
          intro u hu
          refine ⟨?_,Nat.succ_le_succ (least u hu)⟩
          by_cases eq : u = a
          · rw [eq]; exact Nat.le_succ _
          have mem (x) (hx : x ∈ earlier R s r v) : x ∈ s.erase v := by
            obtain ⟨hs,_,lt⟩ := mem_filter.mp hx
            exact mem_erase.mpr ⟨fun e => lt.ne (congrArg r e),hs⟩
          exact l.step (o.restrict (erase_subset _ _)) (mem u hu) (mem a ha)
            (o.clique _ hv _ hu _ ha eq)
        · exact ⟨0,fun u hu => (nv ⟨u,hu⟩).elim,fun h => (nv h).elim⟩
      obtain ⟨z,sl,par⟩ := ex
      let d' (i) := if i = v then z else d i
      have same (u) (hu : u ∈ s) (i) (hi : i ∈ earlier R s r u) : d' i = d i :=
        ite_eq_right (fun e => by
          subst i; exact (mem_filter.mp hi).2.2.not_ge (mx u hu))
      refine ⟨d',?_,?_⟩
      · intro u hu i hi
        rw [same _ hu _ hi]
        by_cases eq : u = v
        · subst u; simpa [d'] using sl i hi
        · rw [show d' u = d u from ite_eq_right eq]
          exact l.slope _ (mem_erase.mpr ⟨eq,hu⟩) i (by rwa [old u hu])
      · intro u hu nh
        by_cases eq : u = v
        · subst u
          obtain ⟨i,hi,lt⟩ := par nh
          exact ⟨i,hi,by rw [same _ hu _ hi]; simpa [d'] using lt⟩
        · have step := l.parent u (mem_erase.mpr ⟨eq,hu⟩)
          rw [old u hu] at step
          obtain ⟨i,hi,lt⟩ := step nh
          exact ⟨i,hi,by rw [same _ hu _ hi,show d' u = d u from ite_eq_right eq]; exact lt⟩
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _ => 0,by simp,by simp⟩

/-- In a connected set the first occupied level remains connected.
Eliminate vertices above it in decreasing rank order. -/
theorem level_link (sl : ∀ v ∈ s, ∀ u ∈ earlier R s r v, d u ≤ d v) (o : OrderWidth R s r k) (con : Linked R s)
    (b : ℕ) (lo : ∀ i ∈ s, b ≤ d i) :
    Linked (sameLevel R d) (s.filter (fun i => d i = b)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : (s.filter (fun i => b < d i)).Nonempty
    · obtain ⟨v,hv,mx⟩ := (s.filter (fun i => b < d i)).exists_max_image r ne
      obtain ⟨hv,gt⟩ := mem_filter.mp hv
      have maximal (i) (hi : i ∈ s) (h : R i v) : r i ≤ r v := by
        by_contra! h'
        have : d v ≤ d i := sl i hi v
          (mem_filter.mpr ⟨hv,o.symm _ hi _ hv h,h'⟩)
        exact h'.not_ge (mx i (mem_filter.mpr ⟨hi,gt.trans_le this⟩))
      have sub := erase_subset v s
      have lev (i) (hi : i ∈ s.erase v) (j) (hj : j ∈ earlier R (s.erase v) r i) :=
        sl i (sub hi) j (earlier_sub sub hj)
      have eq : s.filter (fun i => d i = b) = (s.erase v).filter (fun i => d i = b) := by
        ext i
        simp only [mem_filter,mem_erase]
        exact ⟨fun h => ⟨⟨fun e => gt.ne' ((congrArg d e).symm.trans h.2),h.1⟩,h.2⟩,
          fun h => ⟨h.1.2,h.2⟩⟩
      rw [eq]
      exact ih _ (erase_ssubset hv) lev (o.restrict sub) (o.peel con hv maximal)
        (fun i hi => lo i (sub hi))
    · have eq (i) (hi : i ∈ s) : d i = b :=
        le_antisymm (not_lt.mp (fun h => ne ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)) (lo i hi)
      rw [filter_true_of_mem eq]
      exact con.weaken (fun i hi j hj e => ⟨e,(eq i hi).trans (eq j hj).symm⟩)

end SAP.Contact
