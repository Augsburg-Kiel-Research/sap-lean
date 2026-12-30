/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedClock
public import SAP.CellsTimeMixedCollect
public import SAP.CellsTimeMixedBase

@[expose] public section

/-! Selecting the local interleaving and unwinding the credited higher table rows. -/
namespace SAP.Runtime
open Cells


open Mixed Mixed.Controls Cells.Levels
open scoped Low
set_option synthInstance.maxSize 1024

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MixedCase} {g : Ω → ℤ}
    {s t : ∀ x, (P x).State} {u : ∀ x, Fin (P x).m}
    {b : ∀ x, (P x).Arc} {f : ∀ x, (P x).Frame}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).Item}
    {d : Ω → Bool} {z : ∀ x, Option (P x).Item}
    {es : ∀ x, List (P x).Arc}
    {r : ∀ x, (P x).Row} {rs : ∀ x, List (P x).Row}
variable {ts : ∀ x, List (Fin (P x).m)}

theorem HasMixed.pick (h : HasMixed e P) (hg : Runs e g)
    (hs : HasMixKey e P s) (ht : HasMixKey e P t) (hr : HasMixRows e P rs)
    (hd : HasDates e ts) (K : ℕ) (hk : ∀ x, ((P x).L (g x)).k = K) :
    HasMaybe e (fun x => ((P x).clock (g x) (s x) (t x)).pick (rs x).length)
      (fun x => (P x).pick (g x) (rs x) (ts x) (s x) (t x)) := by
  classical
  let Q := fun x => (P x).clock (g x) (s x) (t x)
  let W := fun x => ((P x).L (g x)).test
  let L := fun x => (P x).L (g x)
  let R := fun x => rows (P x).D.X (rs x)
  have he (x) : (Q x).flagged (W x) = (L x).program (P x).N (s x) (t x) := rfl
  have hh := HasFlags.run (P := Q) (W := W) (B := fun x => (L x).board)
    (n := fun x => (rs x).length) (rows := R) (keep := fun x => (L x).keep)
    (ts := ts) (h.flagged (s := s) (t := t) hg) (h.chain hg hs ht hr) (h.board hg K hk) hd
    (fun x => (L x).good) Quantitative.Cutoff.η MixedCase.hη MixedCase.hu
  apply hh.congr
  intro x
  dsimp only
  rw [he]

theorem HasMixed.callAt (h : HasMixed e P) (hg : Runs e g)
    (hs : HasMixKey e P s) (ht : HasMixKey e P t) (hr : HasMixRows e P rs)
    (hd : HasDates e ts) (K : ℕ) (hk : ∀ x, ((P x).L (g x)).k = K) :
    HasMaybe e (fun x => (P x).saved)
      (fun x => (P x).call (g x) (rs x) (ts x) (s x) (t x)) := by
  let c := read (fun x => ((P x).pick (g x) (rs x) (ts x) (s x) (t x)).toList) e
    (fun x => ((P x).clock (g x) (s x) (t x)).pick (rs x).length)
  have hc : HasMixed c (fun y => P y.w) := h.capture
  have ha : HasMixRows c (fun y => P y.w) (fun y => rs y.w) := hr.capture
  have hj : HasDates c (fun y => y.item.rows) := (Runs.input c).snd.snd
  have he : HasAnswer c (fun y => (P y.w).D)
      (fun y => Levels.current ((P y.w).L (g y.w)) (rs y.w) y.item) :=
    (Runs.input c).snd.fst.snd.snd
  have hb := (hc.collect ha hj).combine he hc.schedule.data
  apply HasMaybe.map (h.pick (ts := ts) hg hs ht hr hd K hk)
    (fun x => Levels.assemble ((P x).L (g x)) (rs x) (s x))
  exact hs.capture.pair ((Runs.input c).snd.fst.fst.pair hb)

end SAP.Runtime
