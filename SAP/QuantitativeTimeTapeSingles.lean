/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTapeFixed
public import SAP.QuantitativeTimeTapeBuild

@[expose] public section

/-! All time-path trials serving zero or one fixed-address body. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R B : Type} [Code R] [Code B]
    {e : Ω → R} {D : Ω → Source} {P : ∀ x, Tape (Tile (D x).Label)}
    {s : ∀ x, Finset (D x).Label} {a b : ∀ x, Option (Tile (D x).Label)}
    {i j : ∀ x, Tile (D x).Label} {t : ∀ x, Time.State (D x).Label}
    {l r : Ω → ℚ} {w : ∀ x, List (Tile (D x).Label)}
    {v : ∀ x, List (List (Tile (D x).Label))}

variable {u : ∀ x, Answer (D x).Label}

theorem singleTrials (hd : HasInput e D) (hs : Jobs e D s)
    (hu : HasAnswer e D u) :
    Tiles e D (fun x => Time.trials (D x).X (s x) (u x)) := by
  let c := read (fun x => Time.states (D x).X (s x)) e (fun x => ⇑(stateCode (D x)))
  have hc : HasInput c (fun y => D y.w) := hd.capture
  have hh : Jobs c (fun y => D y.w) (fun y => s y.w) := hs.capture
  have ht : HasState c (fun y => D y.w) (fun y => y.item) := Runs.item _ _ _
  have hv : HasAnswer c (fun y => D y.w) (fun y => u y.w) := hu.capture
  have hf := fixedTape hc hh hv ht
  have hk := hf.table (.const 0) (b := fun _ => none) (.const []) (HasSet.card (ends hc))
  unfold Time.trials
  apply Scan.bind (timeStates hd hs)
  apply Scan.mapTo hk
  let L := fun y : Cursor (fun x => Time.states (D x).X (s x)) =>
    (Time.fixed (D y.w).X (s y.w) (u y.w) y.item).table 0 none (Tile.ends (D y.w).X).card
  let d := read L c (fun y => chainCode (D y.w))
  have hg : HasInput d (fun y => D y.w.w) := hc.capture
  have hi : Tiles d (fun y => D y.w.w) (fun y => y.item) := Chains.item
  have ha := hi.build hg
  have hb : HasAnswer d (fun y => D y.w.w) (fun y => u y.w.w) := hv.capture
  exact ha.fst.pair (ha.snd.fst.pair (join hg ha.jobs hb))

theorem singles (hd : HasInput e D) (hs : Jobs e D s) :
    Tiles e D (fun x => Time.singles (D x).X (s x)) := by
  let c := read (fun x => Time.requests (D x).X (s x)) e (fun x => (D x).answer)
  have hc : HasInput c (fun y => D y.w) := hd.capture
  have hh : Jobs c (fun y => D y.w) (fun y => s y.w) := hs.capture
  have hi : HasAnswer c (fun y => D y.w) (fun y => y.item) := Runs.item _ _ _
  exact Tiles.checked (Scan.bind (requests hd hs) _ _ (singleTrials hc hh hi)) hd

end Low

end SAP.Runtime
