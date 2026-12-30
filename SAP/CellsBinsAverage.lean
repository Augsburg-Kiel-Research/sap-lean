/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBins
public import SAP.LowerAverage

@[expose] public section

/-! Finite bin colors. Only inclusions of single bins and pairs of distinct bins enter the estimates. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

open Lower (avg)
namespace Sample

variable {A : Type} [Fintype A]

theorem mono {g h : A → ℝ} (le : ∀ a, g a ≤ h a) : avg g ≤ avg h :=
  mul_le_mul_of_nonneg_right (sum_le_sum fun a _ => le a) (by positivity)

theorem add (g h : A → ℝ) : (avg fun a => g a + h a) = avg g + avg h := by
  simp only [avg,sum_add_distrib,add_mul]

theorem sub (g h : A → ℝ) : (avg fun a => g a - h a) = avg g - avg h := by
  simp only [avg,sum_sub_distrib,sub_mul]

theorem mul (c : ℝ) (g : A → ℝ) : (avg fun a => c * g a) = c * avg g := by
  simp only [avg,←mul_sum,mul_assoc]

theorem sum {I : Type} (S : Finset I) (g : A → I → ℝ) :
    (avg fun a => ∑ i ∈ S, g a i) = ∑ i ∈ S, avg fun a => g a i := by
  simp only [avg,←sum_mul]
  rw [sum_comm]

theorem extract [Nonempty A] (g : A → ℝ) : ∃ a, avg g ≤ g a := by
  obtain ⟨a,_,h⟩ := exists_max_image (univ : Finset A) g univ_nonempty
  have he : avg g ≤ avg (fun _ : A => g a) := mono (fun i => h i (mem_univ i))
  exact ⟨a,he.trans_eq (Lower.avg.const _)⟩

def ind (s : Prop) : ℝ := if s then 1 else 0
theorem ind_true {s : Prop} (h : s) : ind s = 1 := ite_eq_left h
theorem ind_false {s : Prop} (h : ¬s) : ind s = 0 := ite_eq_right h
theorem pos (s : Prop) : 0 ≤ ind s := by unfold ind; split <;> norm_num

theorem union_bound {I : Type} (S : Finset I) (g : I → Prop) :
    ind (∃ i ∈ S, g i) ≤ ∑ i ∈ S, ind (g i) := by
  by_cases h : ∃ i ∈ S, g i
  · rw [ind_true h]
    obtain ⟨i,hi,hg⟩ := h
    exact (ind_true hg).symm.le.trans (single_le_sum (f := fun i => ind (g i))
      (fun i _ => pos _) hi)
  rw [ind_false h]
  exact sum_nonneg fun _ _ => pos _

variable {L : ℕ} [NeZero L]

def price (L : ℕ) : ℝ := 1/L
theorem single : (avg fun x : Fin L => ind (x = 0)) = price L := by
  unfold avg
  rw [sum_eq_single (0 : Fin L)]
  · simp [ind,price]
  · exact fun _ _ h => ind_false h
  · simp

variable {B : Finset ℤ}
def color (c : B → Fin L) (i : ℤ) := if h : i ∈ B then c ⟨i,h⟩ = 0 else False

theorem hit {i : ℤ} (hi : i ∈ B) :
    (avg fun c : B → Fin L => ind (color c i)) = price L := by
  simp only [color,dite_eq_left hi]
  exact (Lower.avg.coordinate (⟨i,hi⟩ : B) (fun x : Fin L => ind (x = 0))).trans single

theorem at_most (i : ℤ) : (avg fun c : B → Fin L => ind (color c i)) ≤ price L := by
  by_cases hi : i ∈ B
  · exact (hit hi).le
  simp only [color,dite_eq_right hi,ind_false not_false,Lower.avg.const]
  unfold price
  positivity

theorem two {i j : ℤ} (hi : i ∈ B) (hne : i ≠ j) :
    (avg fun c : B → Fin L => ind (color c i ∧ color c j)) ≤ price L * price L := by
  by_cases hj : j ∈ B
  · simp only [color,dite_eq_left hi,dite_eq_left hj]
    let k : B := ⟨i,hi⟩
    let l : {j : B // j ≠ k} := ⟨⟨j,hj⟩,fun h => hne (congrArg Subtype.val h.symm)⟩
    let g (z : Fin L × ({j : B // j ≠ k} → Fin L)) := ind (z.1 = 0) * ind (z.2 l = 0)
    let e := Equiv.piSplitAt k (fun _ => Fin L)
    have h : (fun c : B → Fin L => ind (c ⟨i,hi⟩ = 0 ∧ c ⟨j,hj⟩ = 0)) =
        fun c => g (e c) := by
      funext c
      change _ = ind (c ⟨i,hi⟩ = 0) * ind (c ⟨j,hj⟩ = 0)
      unfold ind
      split_ifs <;> simp_all
    rw [h,Lower.avg.equiv,Lower.avg.prod]
    simp only [g,mul,Lower.avg.coordinate l (fun x : Fin L => ind (x = 0)),single]
    simp only [avg,←sum_mul]
    rw [mul_right_comm]
    exact le_of_eq (congrArg (· * _) single)
  simp only [color,dite_eq_right hj,and_false,ind_false not_false,Lower.avg.const]
  exact mul_self_nonneg _

end Sample
end
end SAP.Quantitative.Saturation
