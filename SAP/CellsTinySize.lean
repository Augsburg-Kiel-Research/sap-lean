/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSecond

@[expose] public section

/-! The integer range processed by the recursion is linear in the
total binary input size. No positive lower bound on a residual height
is needed. The number of cells per group and the number of shifts are
fixed independently of the input. -/
namespace SAP.Tiny.Layer
open Cells Finset
open Quantitative.Cutoff (e η n σ)

def Bits (b : ℕ) (x : ℚ) := x.den ≤ 2^b ∧ x.num.natAbs ≤ 2^b

theorem Bits.mag {b : ℕ} {x : ℚ} (h : Bits b x) : |x| ≤ 2^b := by
  have hn : (1:ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  apply (le_mul_of_one_le_right (abs_nonneg x) hn).trans
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) x.den),← abs_mul,Rat.mul_den_eq_num,
    ← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast h.2

theorem log_le {u d : ℕ} (h : u ≤ 2^d) : Nat.log 2 u ≤ d := by
  apply (Nat.log_mono_right h).trans
  rw [Nat.log_pow (by decide : 1 < 2)]

theorem residual_level {b : ℕ} {x y : ℚ} (hx : Bits b x) (hy : Bits b y) :
    -(2*(b:ℤ))-1 ≤ level (x-y) ∧ level (x-y) ≤ 3*b+1 := by
  have hd : (x-y).den ≤ 2^(2*b) := by
    rw [two_mul,pow_add]
    exact (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd _ _)).trans
      (Nat.mul_le_mul hx.1 hy.1)
  have he : |x-y| ≤ (2:ℚ)^(b+1) := by
    rw [pow_succ,mul_two]
    exact (abs_sub _ _).trans (add_le_add hx.mag hy.mag)
  have hn : (x-y).num.natAbs ≤ 2^(3*b+1) := by
    have hc := mul_le_mul he (show ((x-y).den:ℚ) ≤ 2^(2*b) by exact_mod_cast hd)
      (Nat.cast_nonneg _) (by positivity)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (x-y).den),← abs_mul,Rat.mul_den_eq_num,
      ← Int.cast_abs,← Nat.cast_natAbs,← pow_add,show b+1+2*b=3*b+1 by omega] at hc
    exact_mod_cast hc
  obtain ⟨hl,hu⟩ := level_bound (x-y)
  have := log_le hd
  have := log_le hn
  omega

theorem group_bound {b a : ℕ} {x y : ℚ} (ha : a ∈ range n)
    (hx : Bits b x) (hy : Bits b y) :
    (group a (level (x-y))).natAbs ≤ 3*b+3 := by
  obtain ⟨hl,hu⟩ := residual_level hx hy
  have hn : (0:ℤ) < n := by exact_mod_cast shifts_pos
  have ha' : (a:ℤ) < n := by exact_mod_cast mem_range.mp ha
  have h₁ : -(3*(b:ℤ)+3) ≤ group a (level (x-y)) := by
    apply (Int.le_ediv_iff_mul_le hn).mpr
    have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ n by omega)
      (show 0 ≤ 3*(b:ℤ)+2 by omega)
    rw [neg_mul,add_mul,mul_assoc]
    linarith only [this,ha',show -(3*(b:ℤ)+2) ≤ level (x-y)/306 by omega]
  have h₂ : group a (level (x-y)) < 3*(b:ℤ)+4 := by
    apply (Int.ediv_lt_iff_lt_mul hn).mpr
    exact lt_of_lt_of_le (by omega) (le_mul_of_one_le_right (by omega) (by omega))
  omega

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)

theorem span_size {b a : ℕ} (ha : a ∈ range n)
    (hc : Bits b X.capacity) (hh : ∀ i, Bits b (X.height i)) :
    span T a ≤ T.ids.length * (3*b+3) := by
  unfold span
  have h := List.sum_le_sum (l := T.ids) (fun i _ => group_bound ha hc (hh i))
  simpa only [List.map_const',List.sum_replicate_nat,room] using h

theorem layer_vertices (r : ℚ) (a : ℕ) (g : ℤ) (l u : ℕ) (H : Table ι) :
    let N := (program T r a g l u H).network
    N.vertices.length = T.ids.length * (2*n+1)+1 ∧
      ∀ i v, (N.edges i v).length ≤ T.ids.length * (2*n+1)+1 := by
  let B := board T r a g
  let P := program T r a g l u H
  have hs : P.marks.length = T.ids.length * (2*n+1) := by
    change (T.ids ×ˢ (List.finRange (2*n+1))).length = _
    rw [List.length_product,List.length_finRange]
  dsimp only
  rw [← hs]
  exact P.sizes B

end SAP.Tiny.Layer
