/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeScan

@[expose] public section

/-! Signed counters for scale indices use one sign bit and the unary
distance to zero on the nonnegative side, or to minus one on the negative
side. This representation is bijective on all machine records. -/
namespace SAP.Runtime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}

def signed (z : ℤ) := (decide (z < 0), if z < 0 then (-z-1).toNat else z.toNat)
def integer (p : Bool × ℕ) : ℤ := if p.1 then -(p.2:ℤ)-1 else (p.2:ℤ)

theorem integer_signed (z : ℤ) : integer (signed z) = z := by
  simp only [signed,integer,decide_eq_true_eq]
  split <;> omega
theorem signed_integer (p : Bool × ℕ) : signed (integer p) = p := by
  rcases p with ⟨_|_,n⟩ <;> simp [signed,integer]
  omega

instance : Code ℤ :=
  ⟨(⟨signed,Function.LeftInverse.injective integer_signed⟩ :
    ℤ ↪ Bool × ℕ).trans code⟩

namespace Runs
variable {a b : Ω → ℤ} {n m : Ω → ℕ}

theorem signedPair (h : Runs e a) : Runs e (fun x => signed (a x)) :=
  h.call (ComputableInPolyTime.of_eq fun _ => rfl)

theorem decodeZ {u : Ω → Bool × ℕ} (h : Runs e u) : Runs e (fun x => integer (u x)) :=
  h.call (ComputableInPolyTime.of_eq (f := integer) (encIn := code) (encOut := code)
    (fun p => by simp [show code (integer p) = code (signed (integer p)) from rfl,signed_integer]))

theorem toNat (h : Runs e a) : Runs e (fun x => (a x).toNat) := by
  apply (h.signedPair.fst.test.branch (.const 0) h.signedPair.snd).congr
  intro x
  simp only [signed,decide_eq_true_eq]
  split <;> omega

theorem minusPart (h : Runs e a) : Runs e (fun x => (-(a x)).toNat) := by
  apply (h.signedPair.fst.test.branch (h.signedPair.snd.plus (.const 1)) (.const 0)).congr
  intro x
  simp only [signed,decide_eq_true_eq]
  split <;> omega

theorem fromParts (h : Runs e n) (k : Runs e m) :
    Runs e (fun x => (n x:ℤ) - m x) := by
  apply ((h.ltN k).pair ((h.ltN k).branch ((k.subN h).subN (.const 1)) (h.subN k))).decodeZ.congr
  intro x
  simp only [integer,decide_eq_true_eq]
  split <;> omega

theorem intCast (h : Runs e n) : Runs e (fun x => (n x : ℤ)) :=
  (h.fromParts (.const 0)).congr fun _ => by simp

theorem absZ (h : Runs e a) : Runs e (fun x => (a x).natAbs) :=
  (h.toNat.plus h.minusPart).congr fun _ => by omega

theorem minusZ (h : Runs e a) : Runs e (fun x => -a x) :=
  (h.minusPart.fromParts h.toNat).congr fun _ => by omega

theorem addZ (h : Runs e a) (k : Runs e b) : Runs e (fun x => a x + b x) :=
  ((h.toNat.plus k.toNat).fromParts (h.minusPart.plus k.minusPart)).congr fun _ => by omega

theorem subZ (h : Runs e a) (k : Runs e b) : Runs e (fun x => a x - b x) :=
  (h.addZ k.minusZ).congr fun _ => by omega

end Runs
end SAP.Runtime
