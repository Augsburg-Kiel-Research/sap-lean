/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerReveal

@[expose] public section

/-! # Splitting a Boolean Fourier polynomial at a coordinate -/

namespace SAP.Lower.Cube
open Function Finset
noncomputable section

variable {L : Type} [Fintype L] [DecidableEq L]

def poly (c : Cube L → ℝ) (y : Cube L) := ∑ a, c a * character a y

def part (i : L) (b : Bool) (c : Cube L → ℝ) (a : Cube L) :=
  if a i = false then c (update a i b) else 0

theorem poly_coeff (f : Cube L → ℝ) : poly (coeff f) = f := funext (inversion f)

theorem coeff_poly (c : Cube L → ℝ) : coeff (poly c) = c := by
  ext a
  unfold coeff poly
  simp only [mul_sum]
  rw [sum_comm]
  have he : ∀ b y, weight y * character a y * (c b * character b y) =
      weight y * character a y * character b y * c b := fun _ _ => by ring
  simp only [he,←sum_mul,orthogonal]
  simp

theorem poly_l2 (c : Cube L → ℝ) :
    (expect fun y => poly c y ^ 2) = ∑ a, c a ^ 2 := by
  simpa only [coeff_poly,expect] using (parseval (poly c)).symm

theorem part_sum (i : L) (b : Bool) (g : Cube L → ℝ) :
    (∑ a : Cube L with a i = false, g (update a i b)) = ∑ a : Cube L with a i = b, g a := by
  refine sum_bij (fun a _ => update a i b) (by simp) ?_ ?_ (by simp)
  · intro a ha z hz he
    have ha' := (mem_filter.mp ha).2
    have hz' := (mem_filter.mp hz).2
    ext j
    by_cases hj : j = i
    · simp [hj,ha',hz']
    · simpa [update_of_ne hj] using congrFun he j
  · intro a ha
    exact ⟨update a i false,by simp,by simp [← (mem_filter.mp ha).2]⟩

theorem part_l2 (i : L) (b : Bool) (c : Cube L → ℝ) :
    (expect fun y => poly (part i b c) y ^ 2) = ∑ a with a i = b, c a ^ 2 := by
  rw [poly_l2,←part_sum i b (fun a => c a ^ 2)]
  simp [part,ite_pow,sum_filter]

theorem part_value (i : L) (b : Bool) (c : Cube L → ℝ) (y : Cube L) :
    poly (part i b c) y =
      ∑ a with a i = b, c a * character (update a i false) y := by
  rw [←part_sum i b (fun a => c a * character (update a i false) y)]
  unfold poly part
  simp only [ite_mul,zero_mul,←sum_filter]
  exact sum_congr rfl fun a ha => by simp [←(mem_filter.mp ha).2]

theorem char_split (i : L) (b : Bool) (a y : Cube L) :
    character a (update y i b) = basis (a i) b * character (update a i false) y := by
  unfold character
  rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase univ (fun j => basis (update a i false j) (y j))
    (mem_univ i)]
  simp only [update_self,show ∀ x, basis false x = 1 from fun _ => rfl,one_mul]
  congr 1
  exact prod_congr rfl fun j hj => by simp [update_of_ne (mem_erase.mp hj).1]

theorem poly_split (i : L) (b : Bool) (c : Cube L → ℝ) (y : Cube L) :
    poly c (update y i b) =
    poly (part i false c) y + chi b * poly (part i true c) y := by
  rw [part_value,part_value,mul_sum]
  unfold poly
  rw [←sum_filter_add_sum_filter_not univ (fun a : Cube L => a i = false)]
  congr 1
  · exact sum_congr rfl fun a ha => by rw [char_split i,(mem_filter.mp ha).2];simp [basis]
  · simp only [Bool.not_eq_false]
    exact sum_congr rfl fun a ha => by
      rw [char_split i,(mem_filter.mp ha).2]
      simp [basis,mul_left_comm]

theorem update_degree (i : L) (a : Cube L) (ha : a i = false) :
    degree (update a i true) = degree a+1 := by
  have he : support (update a i true) = insert i (support a) := by
    ext j
    by_cases hj : j = i <;> simp [support,hj]
  unfold degree
  rw [he,card_insert_of_notMem (by simp [support,ha])]

end
end SAP.Lower.Cube
