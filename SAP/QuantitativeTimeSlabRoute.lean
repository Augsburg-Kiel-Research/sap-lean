/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeSurround
public import SAP.RuntimeTrimDispatch

@[expose] public section

/-! Selecting the best path across both parities of the dyadic slabs. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R S W B : Type} [Code R] [Code S] [Code W] [Code B]
    {e : Ω → R} {P : Ω → Book S W}
    {a b : ∀ x, (P x).σ} {l r : Ω → ℚ}
    {i : ∀ x, (P x).D.Label} {v w : ∀ x, (P x).W}
    {p q : ∀ x, (P x).Piece}

variable {V U : Ω → Finset ℚ} {roof : Ω → ℚ}

abbrev Book.localSlab (P : Book S W) (roof : ℚ) (V : Finset ℚ) (n : ℤ) :=
  Trim.Matrix.withShort P.survey P.D.X P.test roof n V
    (Trim.Broad.solve P.survey P.D.X P.test roof n V)

abbrev HasWide (e : Ω → R) (P : Ω → Book S W) (roof : Ω → ℚ)
    (V : Ω → Finset ℚ) :=
  ∀ {Γ : Type 1} {A : Type} [Code A] (g : Γ → Ω) {z : Γ → A},
    Runs z (fun y => e (g y)) → ∀ {n : Γ → ℤ}, Runs z n →
      HasMatrix z (fun y => P (g y)) (fun y => Trim.Broad.solve (P (g y)).survey
        (P (g y)).D.X (P (g y)).test (roof (g y)) (n y) (V (g y)))

set_option maxHeartbeats 600000 in
theorem HasBook.slabPair (h : HasBook e P) (hu : Rationals e U) (hv : Rationals e V)
    (hr : Runs e roof) (ha : HasMark e P a) (hb : HasMark e P b)
    (hw : HasWide e P roof V) :
    HasPieces e P (fun x => Trim.Matrix.dispatch (P x).survey (P x).D.X
      (U x) (roof x) ((P x).localSlab (roof x) (V x)) (a x) (b x)) := by
  refine h.dispatch hu hr ha hb (F := fun x => (P x).localSlab (roof x) (V x)) ?_ ?_
  · intro d
    have hl := Runs.parity hu hr d
    let c := read (fun x => Trim.Matrix.parity (U x) (roof x) d) e (fun _ i => i)
    have hc : HasBook c (fun y => P y.w) := h.capture
    have hn : Runs c (fun y => y.item) := Runs.slot
    have hm := hw Cursor.w (Runs.input c).fst hn
    apply Scan.mapTo hl.records
    exact hc.withShort hr.capture hn hv.capture hm
  · intro x j hj
    exact (Trim.Broad.wide (D := (P x).survey) (X := (P x).D.X)
      (test := (P x).test) (V := V x) hj).solve.1

end Low

end SAP.Runtime
