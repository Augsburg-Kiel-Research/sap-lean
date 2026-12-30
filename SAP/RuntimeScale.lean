/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeWords
public import SAP.CostPowers
public import SAP.CellsScale

@[expose] public section

/-! # Exact rounding of bounded rational quantities and enumeration costs -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem count_below {n k : ℕ} (p : ℕ → Bool) (hk : k ≤ n)
    (test : ∀ i, p i ↔ i < k) : ((List.range n).filter p).length = k := by
  have he : ((List.range n).filter p).toFinset = Finset.range k := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,test,Finset.mem_range]
    exact and_iff_right_of_imp fun hi => hi.trans_le hk
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),he,Finset.card_range]

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ} {s : Ω → ℚ}

theorem Runs.ceil (h : Runs e s) (k : Runs e n) (hb : ∀ x, ⌈s x⌉₊ ≤ n x) :
    Runs e (fun x => ⌈s x⌉₊) := by
  apply (k.range.keep (fun x i => decide ((i : ℚ) < s x)) (Runs.slot.cast.lt h.capture)).count.congr
  intro x
  exact count_below _ (hb x) (fun i => by simp [Nat.lt_ceil])

theorem Runs.floor (h : Runs e s) (k : Runs e n) (hp : ∀ x, 0 ≤ s x)
    (hb : ∀ x, ⌊s x⌋₊ ≤ n x) :
    Runs e (fun x => ⌊s x⌋₊) := by
  apply (k.range.keep (fun x i => decide (((i+1 : ℕ) : ℚ) ≤ s x))
    ((Runs.slot.plus (.const 1)).cast.le h.capture)).count.congr
  intro x
  apply count_below _ (hb x)
  intro i
  simp only [decide_eq_true_eq,← Nat.le_floor_iff (hp x),Nat.succ_le_iff]

theorem Runs.log₂ (h : Runs e n) : Runs e (fun x => (n x).log2) :=
  (h.call (binary_log_two.comp unary_to_binary)).congr fun _ => Nat.log2_eq_log_two.symm

theorem Runs.padded (h : Runs e n) (η : ℚ) :
    Runs e (fun x => Scale.padded η (n x)) :=
  (h.cast.div (.const η)).ceil ((Runs.const ⌈1/η⌉₊).times h) (fun _ => Scale.padded_le _ _)

theorem Runs.depth (h : Runs e n) (η : ℚ) : Runs e (fun x => Scale.depth η (n x)) :=
  (h.padded η).log₂.plus (.const 1)

theorem Runs.tokens (h : Runs e n) (η : ℚ) : Runs e (fun x => Scale.tokens η (n x)) :=
  (((Runs.const 16).mul (h.depth η).cast).div (.const (η^2))).ceil
    ((Runs.const ⌈16/η^2⌉₊).times (h.depth η)) (fun _ => Scale.tokens_le _ _)

theorem Runs.leaves (h : Runs e n) {η : ℚ} (hp : 0 < η) (hu : η ≤ 1) (hm : ∀ x, 2 ≤ n x) :
    Runs e (fun x => 2^Scale.depth η (n x) : Ω → ℕ) :=
  (h.depth η).twoPow (((Runs.const 2).times (h.padded η)).bound.mono
    (fun x => Scale.leaves_le hp hu (hm x)))

theorem Runs.wordCount (h : Runs e n) {η : ℚ} (hp : 0 < η) (hu : η ≤ 1)
    (hm : ∀ x, 2 ≤ n x) : Bound e (fun x => 2^(2*Scale.tokens η (n x)+1)) := by
  have b := ((h.leaves hp hu hm).powN (2*⌈16/η^2⌉₊)).times (.const 2)
  apply b.bound.mono
  intro x
  rw [pow_succ]
  apply Nat.mul_le_mul_right
  rw [← pow_mul,Nat.mul_comm (Scale.depth η _),Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Scale.tokens_le η _))

end SAP.Runtime
