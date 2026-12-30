/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Lower
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Recovering rank multiplicities without sorting

A prefix inequality at each rank slot gives a dominance order on two
multisets. Their equal cardinalities and the final height constraint
imply equality of all multiplicities. We sum the prefix counts instead
of constructing the two sorted lists.
-/

namespace SAP.Lower
open Finset

variable {α β : Type}

def before (s : Finset α) (rank : α → ℕ) (k : ℕ) : ℕ :=
  (s.filter fun i => rank i < k).card

theorem before_succ (s : Finset α) (rank : α → ℕ) (k : ℕ) :
    before s rank (k+1) = before s rank k + (s.filter fun i => rank i = k).card := by
  unfold before
  simp only [card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem before_sum (s : Finset α) (rank : α → ℕ) {m : ℕ} (hm : ∀ i ∈ s, rank i ≤ m) :
    (∑ k ∈ range m, before s rank (k+1)) + s.sum rank = s.card*m := by
  have he (r : ℕ) (hr : r ≤ m) :
      (∑ k ∈ range m, if r < k+1 then 1 else 0) + r = m := by
    have hu := card_filter_add_card_filter_not (s := range m) (fun k => r < k+1)
    have hd : ((range m).filter fun k => ¬r < k+1) = range r := by
      ext k
      simp only [mem_filter, mem_range]
      omega
    rw [hd, card_range, card_range, card_filter] at hu
    exact hu
  simp only [before, card_filter]
  rw [sum_comm, ← sum_add_distrib]
  exact sum_const_nat fun i hi => he (rank i) (hm i hi)

theorem rank_multiplicity {s : Finset α} {z : Finset β} {rank : α → ℕ} {r : β → ℕ}
    (hc : z.card = s.card)
    (hpre : ∀ k, before z r k ≤ before s rank k)
    (hs : z.sum r ≤ s.sum rank) (k : ℕ) :
    (z.filter fun i => r i = k).card = (s.filter fun i => rank i = k).card := by
  let m := z.sup r + s.sup rank + k + 1
  have hz : ∀ i ∈ z, r i ≤ m := fun i hi => (le_sup hi).trans (by unfold m; omega)
  have ht : ∀ i ∈ s, rank i ≤ m := fun i hi => (le_sup hi).trans (by unfold m; omega)
  have h₁ := before_sum z r hz
  have h₂ := before_sum s rank ht
  rw [hc] at h₁
  have hall := fun i (_ : i ∈ range m) => hpre (i+1)
  have he := (sum_eq_sum_iff_of_le hall).mp (le_antisymm (sum_le_sum hall) (by omega))
  have hk : before z r k = before s rank k := by
    cases k with
    | zero => simp [before]
    | succ k => exact he k (mem_range.mpr (by unfold m; omega))
  have hk' := he k (mem_range.mpr (by unfold m; omega))
  rw [before_succ, before_succ, hk] at hk'
  exact Nat.add_left_cancel hk'

theorem rank_cost (s : Finset α) (rank : α → ℕ) (F ζ : ℚ) :
    (∑ i ∈ s, (F+rank i*ζ)) = s.card*F + (↑(s.sum rank) : ℚ)*ζ := by
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_sum, sum_mul]

/-- Every strict increase costs at least one full step of height. -/
theorem rank_recovery {s : Finset α} {z : Finset β} {rank : α → ℕ} {r : β → ℕ}
    {F ζ ε : ℚ} (hζ : 0 < ζ) (hε : ε < ζ)
    (hc : z.card = s.card) (hpre : ∀ k, before z r k ≤ before s rank k)
    (hh : (∑ i ∈ z, (F+r i*ζ)) ≤ (∑ i ∈ s, (F+rank i*ζ)) + ε) (k : ℕ) :
    (z.filter fun i => r i = k).card = (s.filter fun i => rank i = k).card := by
  apply rank_multiplicity hc hpre
  rw [rank_cost, rank_cost, hc] at hh
  by_contra! h
  have hl : (↑(s.sum rank) : ℚ) + 1 ≤ z.sum r := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right hl hζ.le]

/-- Equal rank multiplicities give a bijection from all designated rewards
to their cells, allowing repeated ranks on both sides. -/
theorem match_ranks {s : Finset α} {z : Finset β} {rank : α → ℕ} {r : β → ℕ}
    (hm : ∀ k, (z.filter fun i => r i = k).card = (s.filter fun i => rank i = k).card) :
    ∃ e : z ≃ s, ∀ i : z, r i = rank (e i) := by
  let Z (k : ℕ) := z.filter fun i => r i = k
  let S (k : ℕ) := s.filter fun i => rank i = k
  let e (k : ℕ) : Z k ≃ S k := Fintype.equivOfCardEq (by simpa [Z, S] using hm k)
  let a (i : z) : Z (r i) := ⟨i, mem_filter.mpr ⟨i.property, rfl⟩⟩
  let g (i : z) : s := ⟨e (r i) (a i), (mem_filter.mp (e (r i) (a i)).property).1⟩
  have hg (i : z) : r i = rank (g i) := (mem_filter.mp (e (r i) (a i)).property).2.symm
  have hh' (k : ℕ) (x : z) (hx : r x = k) :
      (e k ⟨x, mem_filter.mpr ⟨x.property,hx⟩⟩).val = (g x).val := by
    subst k
    rfl
  have hinj : Function.Injective g := by
    intro i j hij
    have h : r i = r j := (hg i).trans ((congrArg (fun x : s => rank x) hij).trans (hg j).symm)
    have hh : ∀ (k : ℕ) (hi : r i = k) (hj : r j = k),
        (e k ⟨i,mem_filter.mpr ⟨i.property,hi⟩⟩).val =
        (e k ⟨j,mem_filter.mpr ⟨j.property,hj⟩⟩).val := by
      intro k hi hj
      rw [hh' k i hi, hh' k j hj, hij]
    exact Subtype.ext (congrArg (fun x : Z (r j) => x.val)
      ((e (r j)).injective (Subtype.ext (hh (r j) h rfl))))
  have hsurj : Function.Surjective g := by
    intro j
    let x := (e (rank j)).symm ⟨j,mem_filter.mpr ⟨j.property,rfl⟩⟩
    let i : z := ⟨x, (mem_filter.mp x.property).1⟩
    refine ⟨i, Subtype.ext ?_⟩
    rw [← hh' (rank j) i (mem_filter.mp x.property).2]
    exact congrArg Subtype.val ((e (rank j)).apply_symm_apply _)
  exact ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, hg⟩

end SAP.Lower
