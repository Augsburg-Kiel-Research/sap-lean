/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeLaneSweep

@[expose] public section

/-!
# An eighth assignment in the absence of the spread bound

The same one-cell solver that takes unit mass in the strong trial takes
an eighth of each task in a weak comparison. No extra solver call is
needed for this regime.
-/
namespace SAP.Quantitative.Rows.Bands
open Finset Cells Cells.Fixed

variable {ι : Type} [LinearOrder ι]
  {X : Instance ι} {rows a : Answer ι} {s : Finset ι} {n : ℤ}

def eighth (s : Finset ι) (i : ι) (_ : Fin 1) : ℚ := if i ∈ s then 1/8 else 0

def TinyEnough (X : Instance ι) (n : ℤ) (i : ι) : Prop :=
  (2:ℚ)^200*X.height i ≤ size n

instance (X : Instance ι) (n : ℤ) (i : ι) : Decidable (TinyEnough X n i) := by
  unfold TinyEnough; infer_instance

theorem eighth_pos {i : ι} {c : Fin 1} : 0 < eighth s i c ↔ i ∈ s := by
  unfold eighth
  split <;> simp_all

variable [Fintype ι]

theorem eighth_fractional (h : Load X rows s) (hg : ∀ i ∈ s, bucket X rows i = n)
    (ht : ∀ i ∈ s, TinyEnough X n i) :
    Fractional X (fun _ => size n) (ε/32) (eighth s) := by
  refine ⟨fun _ => size_pos n,?_,?_,?_,?_⟩
  · intro i _
    unfold eighth
    split <;> norm_num
  · intro i
    simp only [Fin.sum_univ_one,eighth]
    split <;> norm_num
  · intro i c hi
    have hh := ht i (eighth_pos.mp hi)
    have hd : 1/(2:ℚ)^200 ≤ Cells.delta (ε/32) := by rw [delta_eq]; norm_num [ε]
    apply le_trans _ (mul_le_mul_of_nonneg_right hd (size_pos n).le)
    unfold TinyEnough at hh
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
    exact hh
  · intro c t
    calc
      _ = ∑ i ∈ s, eighth s i c * demand X t i := by
        symm
        exact sum_subset (subset_univ _) (fun i _ hi => by simp [eighth,hi])
      _ = 1/8 * ∑ i ∈ s.filter (fun i => bucket X rows i = n ∧ X.Active i t), X.height i := by
        rw [sum_filter,mul_sum]
        exact sum_congr rfl fun i hi => by simp [eighth,hi,demand,hg i hi]
      _ ≤ size n := by linarith only [h.class_load n t]

theorem eighth_value (X : Instance ι) (s : Finset ι) :
    fractionalValue X (eighth s) = X.value s * (1/8) := by
  simp only [fractionalValue,Fin.sum_univ_one,Instance.value,sum_mul]
  calc
    _ = ∑ i ∈ s, X.profit i * eighth s i 0 := by
      symm
      exact sum_subset (subset_univ _) (fun i _ hi => by simp [eighth,hi])
    _ = _ := sum_congr rfl fun i hi => by simp [eighth,hi]

theorem eighth_bound {m : ℕ} (T : Schedule X m)
    (h : Load X rows s) (hg : ∀ i ∈ s, bucket X rows i = n)
    (ht : ∀ i ∈ s, TinyEnough X n i) (ho : Offered X rows a s) :
    X.value s ≤ 16*X.value (chosen T rows a n) := by
  let C := setup T (fun _ => size n) (permit X rows a n) (fun _ => size_pos n)
    ε (by norm_num [ε]) (by norm_num [ε])
  have allow : ∀ i c, 0 < eighth s i c → C.permit i c = true := by
    intro i c hi
    have hm := eighth_pos.mp hi
    apply decide_eq_true
    refine ⟨hg i hm,disjoint_right.mp ho.1 hm,?_⟩
    intro j hj he
    rw [lo,← hg i hm]
    exact (ho.2 i hm j hj he).trans (sub_le_sub_left (Tiny.bracket (h.pos hm)).1 _)
  have he := C.best_approx (eighth_fractional h hg ht) allow
    (by simp only [C,setup]; omega) (by simp only [C,setup]; omega)
  rw [eighth_value] at he
  change (1-11*(ε/32))*(X.value s * (1/8)) ≤ X.value (chosen T rows a n) at he
  unfold ε at he
  linarith only [he,X.value_nonneg s]

end SAP.Quantitative.Rows.Bands
