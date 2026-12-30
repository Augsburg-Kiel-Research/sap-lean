/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerPlanGadget
public import DSA.BoxMachineMarks
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

/-! # Encodings for the reduction on a multitape Turing machine -/

namespace SAP.Lower.Tape
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Data := ℕ × ℕ × ℕ × ℕ × List ℕ
abbrev Row := ℚ × ℚ × ℚ × ℚ
abbrev Output := ℚ × List Row

def dataCode := encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary
  (encList encUnary))))
def rowCode := encProd encRat (encProd encRat (encProd encRat encRat))
def outputCode := encProd encRat (encList rowCode)

section
variable {α : Type} {E : α ↪ List Bool} {a b c : α → ℕ}

@[fun_prop] theorem cast_time (h : ComputableInPolyTime a E encUnary) :
    ComputableInPolyTime (fun x => (a x:ℚ)) E encRat :=
  rat_natCast.comp (unary_to_binary.comp h)

@[fun_prop] theorem power_time (h : ComputableInPolyTime a E encUnary) (d : ℕ) :
    ComputableInPolyTime (fun x => a x ^ d) E encUnary := (unary_pow d).comp h

@[fun_prop] theorem delta_time (h : ComputableInPolyTime a E encUnary) :
    ComputableInPolyTime (fun x => delta (a x)) E encRat :=
  rat_div' (const 1) (rat_mul' (const 100) (rat_pow' (cast_time h) (const 2)))

@[fun_prop] theorem zeta_time (h : ComputableInPolyTime a E encUnary) :
    ComputableInPolyTime (fun x => zeta (a x)) E encRat :=
  rat_div' (delta_time h) (rat_mul' (const 10) (cast_time h))

@[fun_prop] theorem divider_time (h : ComputableInPolyTime a E encUnary) :
    ComputableInPolyTime (fun x => divider (a x)) E encRat :=
  rat_div' (zeta_time h) (rat_mul' (const 10) (cast_time h))

@[fun_prop] theorem initial_time (ha : ComputableInPolyTime a E encUnary)
    (hb : ComputableInPolyTime b E encUnary) :
    ComputableInPolyTime (fun x => initial (a x) (b x)) E encRat :=
  rat_add' (const 1) (rat_mul' (cast_time hb) (delta_time ha))

@[fun_prop] theorem pay_time (ha : ComputableInPolyTime a E encUnary)
    (hb : ComputableInPolyTime b E encUnary) :
    ComputableInPolyTime (fun x => payHeight (a x) (b x)) E encRat :=
  rat_add' (rat_add' (const 1) (rat_mul' (rat_mul' (const 2) (cast_time ha)) (delta_time ha)))
    (rat_mul' (cast_time hb) (zeta_time ha))

@[fun_prop] theorem anchor_time (ha : ComputableInPolyTime a E encUnary) :
    ComputableInPolyTime (fun x => Gadget.anchor (a x)) E encRat :=
  rat_mul' (const 100) (rat_pow' (cast_time ha) (const 2))

@[fun_prop] theorem hscale_time (ha : ComputableInPolyTime a E encUnary) :
    ComputableInPolyTime (fun x => heightScale (a x)) E encUnary :=
  unary_mul' (const 10000) (power_time ha 4)

end

def width (n a b : ℕ) :=
  let c := b+1-a
  2*((c:ℚ) + ((a:ℚ)+b)*c/2*delta n) + ((c-1:ℕ):ℚ)*divider n

theorem width_eq (n a b : ℕ) : width n a b = gapWidth n (Finset.Icc a b) := by
  let S := Finset.Icc a b
  have he : (∑ i ∈ S, ((a : ℚ)+b-i)) = ∑ i ∈ S, (i:ℚ) := by
    refine Finset.sum_bij (fun i _ => a+b-i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i hi j hj h
      have := (Finset.mem_Icc.mp hi).2
      have := (Finset.mem_Icc.mp hj).2
      omega
    · intro i hi
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
      exact ⟨a+b-i,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro i hi
      rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp hi).2;omega),Nat.cast_add]
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at he
  unfold S at he
  rw [Nat.card_Icc] at he
  unfold width gapWidth initial
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.sum_mul,Nat.card_Icc,nsmul_eq_mul]
  dsimp only
  linarith [congrArg (fun q => q*delta n) he]

@[fun_prop] theorem width_time {α : Type} {E : α ↪ List Bool} {a b c : α → ℕ}
    (ha : ComputableInPolyTime a E encUnary) (hb : ComputableInPolyTime b E encUnary)
    (hc : ComputableInPolyTime c E encUnary) :
    ComputableInPolyTime (fun x => width (a x) (b x) (c x)) E encRat := by
  unfold width
  fun_prop

end SAP.Lower.Tape
