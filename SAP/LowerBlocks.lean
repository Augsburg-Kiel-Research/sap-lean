/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerCompleteness

@[expose] public section

/-! # Cutting the blocked point fibers into disjoint runs of D cells -/

namespace SAP.Lower
open Finset

variable {γ : Type} [DecidableEq γ] {n D P : ℕ} {pt : ℕ → γ}

/-- The initial D cells lie in a single fiber. -/
theorem first_block {s : Finset ℕ} (hs : s.Nonempty)
    (hseg : ∀ i ∈ s, ∀ k ∈ s, pt i = pt k →
      ∀ j, i ≤ j → j ≤ k → j ∈ s ∧ pt j = pt i)
    (hd : ∀ w, D ∣ (s.filter fun i => pt i = w).card) :
    Ico (s.min' hs) (s.min' hs+D) ⊆ s.filter fun i => pt i = pt (s.min' hs) := by
  let a := s.min' hs
  let t := s.filter fun i => pt i = pt a
  have ha : a ∈ s := min'_mem s hs
  have ht : t.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  let b := t.max' ht
  have hc : D ≤ t.card := Nat.le_of_dvd (card_pos.mpr ht) (hd _)
  have he : t ⊆ Icc a b :=
    fun i hi => mem_Icc.mpr ⟨min'_le _ _ (mem_filter.mp hi).1,le_max' _ _ hi⟩
  have hb : b ∈ t := max'_mem _ _
  have hu := hc.trans (card_le_card he)
  rw [Nat.card_Icc] at hu
  intro i hi
  change i ∈ Ico a (a+D) at hi
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  exact mem_filter.mpr (hseg _ ha _ (mem_filter.mp hb).1 (mem_filter.mp hb).2.symm
    _ hl (by omega))

theorem ordered_runs {s : Finset ℕ} (hD : 0 < D) (hs : s ⊆ Icc 1 n)
    (hseg : ∀ i ∈ s, ∀ k ∈ s, pt i = pt k →
      ∀ j, i ≤ j → j ≤ k → j ∈ s ∧ pt j = pt i)
    (hd : ∀ w, D ∣ (s.filter fun i => pt i = w).card) (hc : s.card = P*D) :
    ∃ left : Fin P → ℕ, (∀ k, left k+D ≤ n) ∧
      (∀ i j : Fin P, i.val < j.val → left i+D ≤ left j) ∧
      (∀ i, i ∈ s ↔ ∃ k, left k < i ∧ i ≤ left k+D) := by
  induction P generalizing s with
  | zero =>
      have he := card_eq_zero.mp (hc.trans (zero_mul _))
      exact ⟨Fin.elim0,fun k => Fin.elim0 k,fun k => Fin.elim0 k,by simp [he]⟩
  | succ P ih =>
      rw [Nat.succ_mul] at hc
      have hne : s.Nonempty := card_pos.mp (by omega)
      let a := s.min' hne
      let t := Ico a (a+D)
      have ha : 1 ≤ a := (mem_Icc.mp (hs (min'_mem _ hne))).1
      have ht : t ⊆ s.filter (fun i => pt i = pt a) := first_block hne hseg hd
      have ht' : t ⊆ s := ht.trans (filter_subset _ _)
      have he : t.card = D := by unfold t; rw [Nat.card_Ico];omega
      have hb : a+D-1 ≤ n := (mem_Icc.mp (hs (ht' (mem_Ico.mpr ⟨by omega,by omega⟩)))).2
      have hrem (i) (hi : i ∈ s \ t) : a+D ≤ i := by
        obtain ⟨hi',hu⟩ := mem_sdiff.mp hi
        have hmin : a ≤ i := min'_le _ _ hi'
        exact le_of_not_gt fun h => hu (mem_Ico.mpr ⟨hmin,h⟩)
      have hs' : s \ t ⊆ Icc 1 n := sdiff_subset.trans hs
      have hseg' : ∀ i ∈ s \ t, ∀ k ∈ s \ t, pt i = pt k →
          ∀ j, i ≤ j → j ≤ k → j ∈ s \ t ∧ pt j = pt i := by
        intro i hi k hk he j hl hu
        obtain ⟨hj,hj'⟩ := hseg _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hk).1 he j hl hu
        exact ⟨mem_sdiff.mpr ⟨hj,fun h =>
          (not_lt.mpr ((hrem _ hi).trans hl)) (mem_Ico.mp h).2⟩,hj'⟩
      have hd' (w) : D ∣ ((s \ t).filter fun i => pt i = w).card := by
        by_cases hw : w = pt a
        · subst w
          have hr : ((s \ t).filter fun i => pt i = pt a) =
              (s.filter fun i => pt i = pt a) \ t := by ext; simp;tauto
          rw [hr,card_sdiff_of_subset ht,he]
          exact Nat.dvd_sub (hd _) (dvd_refl _)
        · have hr : ((s \ t).filter fun i => pt i = w) = s.filter fun i => pt i = w := by
            ext i
            simp only [mem_filter,mem_sdiff]
            exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
              ⟨⟨h.1,fun hi => hw (h.2.symm.trans (mem_filter.mp (ht hi)).2)⟩,h.2⟩⟩
          rw [hr]
          exact hd _
      have hc' : (s \ t).card = P*D := by rw [card_sdiff_of_subset ht',he,hc];omega
      obtain ⟨f,hf,ho,hmem⟩ := ih hs' hseg' hd' hc'
      let left : Fin (P+1) → ℕ := Fin.cons (a-1) f
      have hzero : left 0 = a-1 := Fin.cons_zero _ _
      have hsucc (k : Fin P) : left k.succ = f k := Fin.cons_succ _ _ _
      refine ⟨left,?_,?_,?_⟩
      · intro k
        cases k using Fin.cases with
        | zero => rw [hzero];omega
        | succ k => rw [hsucc];exact hf k
      · intro i j h
        cases j using Fin.cases with
        | zero => simp at h
        | succ j =>
          rw [hsucc]
          cases i using Fin.cases with
          | zero =>
            rw [hzero]
            have h₀ := hrem (f j+1) ((hmem _).mpr ⟨j,by omega,by omega⟩)
            omega
          | succ i => rw [hsucc];exact ho i j (by simpa using h)
      · intro i
        constructor
        · intro hi
          by_cases h : i ∈ t
          · have := mem_Ico.mp h
            exact ⟨0,by rw [hzero];omega,by rw [hzero];omega⟩
          · obtain ⟨k,hl,hr⟩ := (hmem i).mp (mem_sdiff.mpr ⟨hi,h⟩)
            exact ⟨k.succ,by rw [hsucc];exact hl,by rw [hsucc];exact hr⟩
        · rintro ⟨k,hl,hr⟩
          cases k using Fin.cases with
          | zero =>
              rw [hzero] at hl hr
              exact ht' (mem_Ico.mpr ⟨by omega,by omega⟩)
          | succ k =>
              rw [hsucc] at hl hr
              exact (mem_sdiff.mp ((hmem i).mpr ⟨k,hl,hr⟩)).1

namespace Gadget
variable {m : ℕ} (G : Gadget n m P)

theorem block_answer (hc : Consecutive pt id) (openPoints : Finset γ)
    (hd : ∀ w, G.D ∣ ((Icc 1 n).filter fun i => pt i = w).card)
    (hs : ((Icc 1 n).filter fun i => pt i ∉ openPoints).card = P*G.D) :
    ∃ R : G.Runs, R.opened = (Icc 1 n).filter fun i => pt i ∈ openPoints := by
  let s := (Icc 1 n).filter fun i => pt i ∉ openPoints
  have hdiv (w) : G.D ∣ (s.filter fun i => pt i = w).card := by
    by_cases hw : w ∈ openPoints
    · have he : (s.filter fun i => pt i = w) = ∅ := by
        exact filter_false_of_mem fun i hi he => (mem_filter.mp hi).2 (he.symm ▸ hw)
      rw [he,card_empty];exact dvd_zero _
    · have he : (s.filter fun i => pt i = w) = (Icc 1 n).filter fun i => pt i = w := by
        ext i; simp only [s,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hw⟩,h.2⟩⟩
      rw [he];exact hd _
  have hg : ∀ i ∈ s, ∀ k ∈ s, pt i = pt k →
      ∀ j, i ≤ j → j ≤ k → j ∈ s ∧ pt j = pt i := by
    intro i hi k hk he j hl hr
    have hu := (hc i j k hl hr he).symm
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(mem_Icc.mp (mem_filter.mp hi).1).1.trans hl,hr.trans (mem_Icc.mp (mem_filter.mp hk).1).2⟩,
      hu.symm ▸ (mem_filter.mp hi).2⟩,hu⟩
  obtain ⟨left,hf,ho,hmem⟩ := ordered_runs (by have := G.large;omega : 0 < G.D)
    (filter_subset _ _) hg hdiv hs
  let R : G.Runs := ⟨left,hf,ho⟩
  refine ⟨R,?_⟩
  classical
  have hf' (i : Fin n) : R.free i ↔ label i ∉ s := by
    rw [hmem]
    change (∀ k, i.val < left k ∨ left k+G.D ≤ i.val) ↔ _
    unfold label
    push Not
    exact forall_congr' fun k => by omega
  ext i
  constructor
  · intro hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have ht : label x ∈ Icc 1 n := mem_Icc.mpr ⟨by unfold label;omega,x.isLt⟩
    exact mem_filter.mpr ⟨ht,by
      by_contra hu
      exact (hf' x).mp (mem_filter.mp hx).2 (mem_filter.mpr ⟨ht,hu⟩)⟩
  · intro hi
    obtain ⟨hu,hw⟩ := mem_filter.mp hi
    obtain ⟨hl,hr⟩ := mem_Icc.mp hu
    let x : Fin n := ⟨i-1,by omega⟩
    have he : label x = i := by unfold label x;simp;omega
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(hf' x).mpr ?_⟩,he⟩
    rw [he]
    exact fun h => (mem_filter.mp h).2 hw

end Gadget
end SAP.Lower
