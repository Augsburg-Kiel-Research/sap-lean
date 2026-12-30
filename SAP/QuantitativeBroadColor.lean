/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadCell

@[expose] public section

/-!
# Eighteen classes of compatible cells

At the finest relevant dyadic scale compare the left endpoints,
measured in ninths, modulo nine. Multiplication by two preserves
and reflects equality modulo nine. At any common color the three
subdivision points of a larger cell are grid boundaries for all
smaller cells.
-/
namespace SAP.Quantitative.Trim.Broad.Cell
open Tiny

def color (m : ℤ) (Q : Cell) :=
  (Q.n % 2,(Q.k * 2^(Q.n-m).toNat) % 9)

theorem cancel_twos (k : ℕ) {a b : ℤ} (h : a*2^k % 9 = b*2^k % 9) :
    a % 9 = b % 9 := by
  induction k with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc] at h
    exact ih (by omega)

theorem ratio {a b : ℤ} (h : b ≤ a) : pow2 a = (2:ℚ)^(a-b).toNat * pow2 b := by
  have he : a = ((a-b).toNat:ℤ)+b := by omega
  calc
    pow2 a = pow2 (((a-b).toNat:ℤ)+b) := congrArg pow2 he
    _ = _ := by rw [pow2,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),zpow_natCast]; rfl

variable {Q P : Cell} {m : ℤ}

theorem aligned (hn : P.n ≤ Q.n) (hm : m ≤ P.n) (hc : color m Q = color m P) :
    ∃ k : ℤ, Q.l = P.l + k*P.width := by
  have he : (Q.n-m).toNat = (Q.n-P.n).toNat + (P.n-m).toNat := by omega
  have hh : Q.k * 2^(Q.n-m).toNat % 9 = P.k * 2^(P.n-m).toNat % 9 :=
    congrArg Prod.snd hc
  rw [he,pow_add,← mul_assoc] at hh
  have hd := cancel_twos _ hh
  let a := Q.k * 2^(Q.n-P.n).toNat
  have hm' : a = P.k + 9 * (a / 9 - P.k / 9) := by
    change a%9 = P.k%9 at hd
    omega
  refine ⟨a/9 - P.k/9,?_⟩
  have hy : (Q.k:ℚ) * 2^(Q.n-P.n).toNat = P.k + 9*((a/9 - P.k/9:ℤ):ℚ) := by
    exact_mod_cast hm'
  rw [l,l,width,width,ratio hn,← mul_assoc,hy]
  ring

def Crosses (P : Cell) (z : ℚ) := P.l < z ∧ z < P.r

theorem avoids {z : ℚ} (h : ∃ k : ℤ, z = P.l + k*P.width) : ¬P.Crosses z := by
  obtain ⟨k,rfl⟩ := h
  rintro ⟨hl,hr⟩
  have hp := P.pos
  rcases le_or_gt k 0 with hk|hk
  · have hh : (k:ℚ) ≤ 0 := by exact_mod_cast hk
    linarith only [hl,mul_nonpos_of_nonpos_of_nonneg hh hp.le]
  · have hh : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    unfold r at hr
    linarith only [hr,mul_le_mul_of_nonneg_right hh hp.le]

theorem boundaries (hn : P.n < Q.n) (hm : m ≤ P.n) (hc : color m Q = color m P) :
    ¬P.Crosses Q.l ∧ ¬P.Crosses Q.s ∧ ¬P.Crosses Q.t ∧ ¬P.Crosses Q.r := by
  have he : Q.n%2 = P.n%2 := congrArg Prod.fst hc
  have hp : P.n ≤ Q.n-2 := by omega
  let b : ℤ := 2^((Q.n-2)-P.n).toNat
  have hx : Q.width = 4*(b:ℚ)*P.width := by
    have hz : Q.n = ((Q.n-2)+1)+1 := by omega
    calc
      Q.width = pow2 (((Q.n-2)+1)+1) := congrArg pow2 hz
      _ = _ := by rw [Tiny.succ,Tiny.succ,ratio hp]; simp only [b,Int.cast_pow,
        Int.cast_ofNat,width]; ring
  obtain ⟨k,hk⟩ := aligned hn.le hm hc
  refine ⟨avoids ⟨k,hk⟩,avoids ⟨k+b,?_⟩,avoids ⟨k+2*b,?_⟩,avoids ⟨k+4*b,?_⟩⟩
  all_goals simp only [s,t,r,hk,hx,Int.cast_add,Int.cast_mul,Int.cast_ofNat]; ring

end SAP.Quantitative.Trim.Broad.Cell
