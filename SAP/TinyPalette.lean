/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TinyShift

@[expose] public section

/-! A group uses a fixed number of cells regardless of the scale of its
smallest positive mark. The 306 omitted scales separate the address ranges
and make the entire current palette available at any higher mark. -/
namespace SAP.Tiny
open Finset Quantitative.Cutoff

def levels (a : ℕ) (g : ℤ) := Ico (first a g-305) (first a (g+1)-306)
def palette (r : ℚ) (a : ℕ) (g : ℤ) : Finset Place :=
  (univ ×ˢ (levels a g ×ˢ (univ : Finset (Fin (trial.n+1))))).filter
    fun p => trial.right p.2 ≤ r

variable {a : ℕ} {g g' : ℤ} {r : ℚ} {p q : Place}

theorem member : p ∈ palette r a g ↔ p.2.1 ∈ levels a g ∧ trial.right p.2 ≤ r := by
  simp [palette]

theorem size (r : ℚ) (a : ℕ) (g : ℤ) :
    (palette r a g).card ≤ 2 * (306*n * (n+1)) := by
  have he : (levels a g).card ≤ 306*n := by
    rw [levels,Int.card_Ico,first,first,mul_add (n:ℤ),mul_one]
    omega
  apply (card_filter_le _ _).trans
  rw [card_product,card_product,card_univ,card_univ,Fintype.card_bool,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)

theorem first_mono (a : ℕ) : Monotone (first a) := by
  intro i j h
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg n)) _) (by norm_num)

theorem disjoint (h : g < g') (hp : p ∈ palette r a g) (hq : q ∈ palette r a g') :
    trial.right p.2 ≤ trial.left q.2 := by
  have hu := (mem_Ico.mp (member.mp hp).1).2
  have hl := (mem_Ico.mp (member.mp hq).1).1
  have := first_mono a (show g+1 ≤ g' by omega)
  exact trial.order p.2 q.2 (.inl (by omega))

theorem offered_above (hp : p ∈ palette r a g) {s : ℚ} (hs : 0 < s)
    (hh : g < group a (level s)) : trial.right p.2 ≤ e*s/2 := by
  have hu := (mem_Ico.mp (member.mp hp).1).2
  have hf := first_mono a (show g+1 ≤ group a (level s) by omega)
  have hl := (bounds a (level s)).1
  have hk : p.2.1+152 ≤ level s := by omega
  have h := (mono.monotone hk).trans (bracket hs).1
  apply (trial.band p.2).2.trans
  rw [succ]
  apply (mul_le_of_le_one_left (by linarith [positive p.2.1])
    (show 1-3*trial.γ ≤ 1 by linarith [trial.pos])).trans
  have eq : e*pow2 (p.2.1+152)/2 = 2*pow2 p.2.1 := by
    rw [pow2,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    norm_num [pow2,e,n]
    ring
  rw [← eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h trial.pos.le) (by norm_num)

theorem listed {s : ℚ} {b : ℝ} (ha : a ∈ range n) (hs : 0 < s)
    (h : omitted (level s) ≠ a) (loc : trial.Location s b p.2)
    (hfit : trial.right p.2 ≤ r) : p ∈ palette r a (group a (level s)) := by
  obtain ⟨hl,hu⟩ := distance s hs loc
  have hh := retained ha h
  have hm := (bounds a (level s)).1
  exact member.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hfit⟩

end SAP.Tiny
