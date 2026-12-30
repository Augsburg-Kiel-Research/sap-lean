/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Volume
public import SAP.CellsComparison
public import SAP.Separation

@[expose] public section

/-! A rational comparison for the strip. Each small task uses only the
cell containing its bottom. Subtracting an η fraction pays for the part
that can protrude past the top. The construction also works for irrational
comparison bottoms and leaves the other tasks available as explicit jobs. -/

namespace SAP.Slit
open Finset Cells
noncomputable section

def edge (r v : ℚ) {m : ℕ} (c : Fin m) : ℚ := r + c.val*v

variable {ι : Type} {X : Instance ι} {s : Finset ι} {y : ι → ℝ}
  {η v r : ℚ} {m : ℕ}

theorem edges (hr : 0 ≤ r) (hv : 0 < v) (hc : 2*r + m*v = X.capacity) :
    (∀ c : Fin m, 0 ≤ edge r v c) ∧
    (∀ c : Fin m, edge r v c + v ≤ X.capacity) ∧
    ∀ c d : Fin m, c ≠ d → edge r v c + v ≤ edge r v d ∨ edge r v d + v ≤ edge r v c := by
  have step (i j : ℕ) (h : i < j) : r + i*v + v ≤ r + j*v := by
    have := mul_le_mul_of_nonneg_right (show (i:ℚ)+1 ≤ j by exact_mod_cast h) hv.le
    linarith
  refine ⟨fun c => by unfold edge; positivity,fun c => (step _ _ c.isLt).trans (by linarith),?_⟩
  intro c d ne
  exact (lt_or_gt_of_ne (show c.val ≠ d.val from fun he => ne (Fin.ext he))).imp
    (step c.val d.val) (step d.val c.val)

theorem locate {z : ℝ} (hv : 0 < v) (hc : 2*r + m*v = X.capacity)
    (hz : r ≤ z) (ht : z < X.capacity - (r:ℝ)) :
    ∃ c : Fin m, (edge r v c : ℝ) ≤ z ∧ z < (edge r v c : ℝ) + v := by
  have hvr := Rat.cast_pos (K := ℝ) |>.mpr hv
  have hcr : (2:ℝ)*r + m*v = X.capacity := by exact_mod_cast hc
  have hn := div_nonneg (sub_nonneg.mpr hz) hvr.le
  let k := ⌊(z-r)/v⌋₊
  have hk : k < m := (Nat.floor_lt hn).mpr ((div_lt_iff₀ hvr).mpr (by linarith))
  refine ⟨⟨k,hk⟩,?_⟩
  have hu := (div_lt_iff₀ hvr).mp (Nat.lt_floor_add_one ((z-r)/v))
  have hl := (le_div_iff₀ hvr).mp (Nat.floor_le hn)
  simp only [edge,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,k]
  constructor <;> linarith

variable [Fintype ι] [DecidableEq ι]

def slices (s : Finset ι) (c : ι → Fin m) (η : ℚ) (i : ι) (j : Fin m) :=
  if i ∈ s ∧ c i = j then 1-η else 0

theorem slices_value (c : ι → Fin m) :
    fractionalValue X (slices s c η) = (1-η) * X.value s := by
  rw [fractionalValue,Instance.value,mul_sum,← sum_filter_of_ne (s := univ) (p := (· ∈ s))]
  · rw [show (univ.filter (· ∈ s)) = s by ext; simp]
    apply sum_congr rfl
    intro i hi
    simp [slices,hi,mul_comm]
  · intro i _ h
    by_contra he
    simp [slices,he] at h

theorem slices_valid (hy : X.Fits s y) (c : ι → Fin m) (hv : 0 < v) (he : 0 < η)
    (he' : η ≤ 1/32) (hh : ∀ i ∈ s, X.height i ≤ delta η*v)
    (hl : ∀ i ∈ s, (edge r v (c i):ℝ) ≤ y i ∧ y i < (edge r v (c i):ℝ)+v) :
    Fractional X (fun _ => v) η (slices s c η) := by
  refine ⟨fun _ => hv,?_,?_,?_,?_⟩
  · intro i j
    unfold slices
    split <;> linarith
  · intro i
    by_cases hi : i ∈ s
    · simp [slices,hi]; linarith
    · simp [slices,hi]
  · intro i j hij
    unfold slices at hij
    split at hij
    next h => exact hh i h.1
    next => exact False.elim (lt_irrefl _ hij)
  · intro j t
    let T := univ.filter (fun i => (i ∈ s ∧ c i = j) ∧ X.Active i t)
    have sub : T ⊆ s := fun i hi => (mem_filter.mp hi).2.1.1
    have lim : delta η ≤ η := (delta_le_cube _).trans
      (pow_le_of_le_one he.le (by linarith) (by decide))
    have cap : T.sum X.height ≤ (1+η)*v := by
      apply slot_volume (bottom := (edge r v j:ℝ)) hy sub
        (fun i hi => (mem_filter.mp hi).2.2) (by positivity)
      · intro i hi
        rw [← (mem_filter.mp hi).2.1.2]
        exact (hl i (sub hi)).1
      · intro i hi
        rw [← (mem_filter.mp hi).2.1.2]
        have h₁ : (X.height i:ℝ) ≤ (η:ℝ)*v := by
          exact_mod_cast (hh i (sub hi)).trans (mul_le_mul_of_nonneg_right lim hv.le)
        push_cast
        linarith [(hl i (sub hi)).2]
    have eq : ∑ i, slices s c η i j * demand X t i = (1-η) * T.sum X.height := by
      rw [mul_sum,sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [slices,demand]
      split <;> split <;> simp_all
    rw [eq]
    refine (mul_le_mul_of_nonneg_left cap (by linarith : 0 ≤ 1-η)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hv.le (by nlinarith [sq_nonneg η])

end
end SAP.Slit
