/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeExtrema
public import SAP.RuntimeTrimRates

@[expose] public section

/-! Binary cell labels. Compute the integer index in binary, then keep just the four rational boundaries. -/
namespace SAP.Runtime.Low
open Quantitative Quantitative.Trim Quantitative.Trim.Broad Finset
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source}
    {L U : ∀ x, (D x).Label → ℚ} {s : ∀ x, Finset (D x).Label}
    {a : ∀ x, Answer (D x).Label} {i : ∀ x, (D x).Label} {v : Ω → ℚ}

open Turing.MultiTapeTM ComputableInPolyTime

theorem floorRat (h : Runs e v) :
    Runs e (fun x => (⌊v x⌋ : ℚ)) :=
  h.call (rat_intCast.comp rat_floor)

theorem floorNatRat (h : Runs e v) :
    Runs e (fun x => (⌊v x⌋₊ : ℚ)) := by
  apply ((floorRat h).max (.const 0)).congr
  intro x
  by_cases hv : 0 ≤ v x
  · rw [← Int.natCast_floor_eq_floor hv,Int.cast_natCast,max_eq_left (by positivity)]
  have he : ⌊v x⌋ ≤ 0 := (Int.floor_mono (le_of_not_ge hv)).trans_eq (by simp)
  rw [Nat.floor_of_nonpos (le_of_not_ge hv),Nat.cast_zero,max_eq_right (by exact_mod_cast he)]

def four (Q : Broad.Cell) := (Q.l,Q.s,Q.t,Q.r)
abbrev HasFour (e : Ω → R) (Q : Ω → Broad.Cell) := Runs e (fun x => four (Q x))

variable {l r : Ω → ℚ} {n : Ω → ℤ} {V : Ω → Finset ℚ} {G : Ω → Broad.Grid}

theorem cell_choose (hl : Runs e l) (hr : Runs e r) :
    HasFour e (fun x => Broad.Cell.choose (l x) (r x)) := by
  have hw := (((Runs.const 8).mul (hr.sub hl)).div (.const 3)).level.pow2
  have hx := (hr.sub hw).max (hl.sub (hw.div (.const 4)))
  have hj := (floorRat (((Runs.const 9).mul hx).div hw)).add (.const 1)
  have he := (hj.mul hw).div (.const 9)
  apply (he.pair ((he.add (hw.div (.const 4))).pair
    ((he.add (hw.div (.const 2))).pair (he.add hw)))).congr
  intro x
  simp only [four,Broad.Cell.choose,Broad.Cell.l,Broad.Cell.s,Broad.Cell.t,Broad.Cell.r,
    Broad.Cell.width,Broad.Cell.index,Int.cast_add,Int.cast_one]

structure HasGrid (e : Ω → R) (G : Ω → Broad.Grid) : Prop where
  cells : Scan e (fun x => (G x).cells) (fun _ => four)
  low : Runs e (fun x => (G x).low)
  high : Runs e (fun x => (G x).high)

theorem broadGrid (hr : Runs e r) (hn : Runs e n) (hv : Rationals e V) :
    HasGrid e (fun x => Broad.grid (r x) (n x) (V x)) := by
  refine ⟨?_,hn.low,hr.high hn⟩
  apply Scan.mapTo (hv.sorted.product hv.sorted).records
  exact cell_choose (hn.low.capture.max Runs.slot.fst) Runs.slot.snd

theorem HasGrid.points (h : HasGrid e G) :
    Runs e (fun x => (G x).points) := by
  apply h.low.cons
  apply h.high.cons
  have hs := Runs.item (fun x => (G x).cells) e (fun _ => four)
  apply Scan.flatMap h.cells
  exact hs.fst.cons (hs.snd.fst.cons (hs.snd.snd.fst.cons hs.snd.snd.snd.single))

theorem HasGrid.ends (h : HasGrid e G) :
    Rationals e (fun x => (G x).points.toFinset) :=
  Scan.toSet (a := fun _ => Function.Embedding.refl ℚ) h.points.records

end SAP.Runtime.Low
