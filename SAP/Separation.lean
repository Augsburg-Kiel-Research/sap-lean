/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Slit

@[expose] public section

/-! A direct way to insert clearance between medium and small rectangles.
Each height band of width d contributes two extra grid cells. Medium
rectangles receive one additional cell at their bottom. When the lower
rectangle is medium the upper one is at least one band farther up. -/
namespace SAP.Slit
noncomputable section

variable {ι : Type} {X : Instance ι} {s : Finset ι} {y : ι → ℝ}
  {d w v r : ℝ} {q n : ℕ}

def shift (X : Instance ι) (y : ι → ℝ) (d v r : ℝ) (i : ι) :=
  r + y i + 2*(⌊y i/d⌋₊:ℝ)*v + if d ≤ X.height i then v else 0

def gap (X : Instance ι) (d v : ℝ) (i j : ι) :=
  if (d ≤ X.height i ↔ d ≤ X.height j) then 0 else v

theorem ordered {i j : ι} (h : y i + X.height i ≤ y j) (hi : 0 ≤ y i)
    (hd : 0 < d) (hv : 0 ≤ v) (r : ℝ) :
    shift X y d v r i + X.height i + gap X d v i j ≤ shift X y d v r j := by
  have le : y i ≤ y j := by linarith [X.height_pos i]
  have hm := Nat.floor_mono (div_le_div_of_nonneg_right le hd.le)
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hm) hv
  by_cases hb : d ≤ X.height i
  · have hs : ⌊y i/d⌋₊+1 ≤ ⌊y j/d⌋₊ := by
      rw [← Nat.floor_add_one (div_nonneg hi hd.le)]
      apply Nat.floor_mono
      rw [div_add_one hd.ne']
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    have hu := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hs) hv
    push_cast at hu
    by_cases hj : d ≤ X.height j <;> simp only [shift,gap,hb,hj] <;> norm_num <;> linarith
  · by_cases hj : d ≤ X.height j <;> simp only [shift,gap,hb,hj] <;> norm_num <;> linarith

theorem clearance (hy : X.Fits s y) (ht : ∀ i ∈ s, y i + X.height i ≤ X.capacity - w)
    (hd : 0 < d) (hv : 0 ≤ v) (hr : 0 ≤ r) (hc : (X.capacity:ℝ) ≤ q*d)
    (hs : 2*r + (2*q+1)*v ≤ w) :
    let z := shift X y d v r
    X.Fits s z ∧ (∀ i ∈ s, r ≤ z i ∧ z i + X.height i ≤ X.capacity-r) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X.Meet i j →
        z i + X.height i + gap X d v i j ≤ z j ∨ z j + X.height j + gap X d v j i ≤ z i := by
  let z := shift X y d v r
  have inside (i : ι) (hi : i ∈ s) : r ≤ z i ∧ z i + X.height i ≤ X.capacity-r := by
    have hi0 := hy.bottom i hi
    have hh := hy.top i hi
    have hq : ⌊y i/d⌋₊ ≤ q := Nat.floor_le_of_le ((div_le_iff₀ hd).mpr
      (by linarith [X.height_pos i]))
    have hm := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hq) hv
    have hp : 0 ≤ (⌊y i/d⌋₊:ℝ)*v := by positivity
    unfold z shift
    split <;> constructor <;> linarith [ht i hi]
  have sep (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (ne : i ≠ j) (hm : X.Meet i j) :
      z i + X.height i + gap X d v i j ≤ z j ∨ z j + X.height j + gap X d v j i ≤ z i :=
    (hy.sep i hi j hj ne hm).imp (fun h => ordered h (hy.bottom i hi) hd hv r)
      (fun h => ordered h (hy.bottom j hj) hd hv r)
  have hg (i j : ι) : 0 ≤ gap X d v i j := by unfold gap; split <;> first | exact hv | exact le_rfl
  refine ⟨⟨fun i hi => hr.trans (inside i hi).1,
    fun i hi => (inside i hi).2.trans (sub_le_self _ hr),?_⟩,inside,sep⟩
  intro i hi j hj ne hm
  exact (sep i hi j hj ne hm).imp
    (le_trans (le_add_of_nonneg_right (hg i j))) (le_trans (le_add_of_nonneg_right (hg j i)))

end
end SAP.Slit
