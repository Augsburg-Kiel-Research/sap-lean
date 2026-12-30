/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedCall
public import SAP.CellsTimeMixedRanges

@[expose] public section

/-! The whole table at one mixed rank, including every time interval and boundary pair. -/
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

theorem HasMixed.fillAt (h : HasMixed e P) (hg : Runs e g) (hr : HasMixRows e P rs)
    (K : ℕ) (hk : ∀ x, ((P x).L (g x)).k = K) :
    HasMixRows e P (fun x => (P x).fill (g x) (rs x)) := by
  let l := fun x => Levels.jobs (P x).N
  let c := read l e (fun x v => (v.1.map Fin.val,(P x).key v.2.1,(P x).key v.2.2))
  have hc : HasMixed c (fun y => P y.w) := h.capture
  have hd : HasDates c (fun y => y.item.1) := (Runs.input c).snd.fst
  have hs : HasMixKey c (fun y => P y.w) (fun y => y.item.2.1) := (Runs.input c).snd.snd.fst
  have ht : HasMixKey c (fun y => P y.w) (fun y => y.item.2.2) := (Runs.input c).snd.snd.snd
  have ha : HasMixRows c (fun y => P y.w) (fun y => rs y.w) := hr.capture
  exact Scan.options h.jobs (fun x v => (P x).call (g x) (rs x) v.1 v.2.1 v.2.2)
    (hc.callAt (ts := fun y : Cursor l => y.item.1) hg.capture hs ht ha hd K (fun y => hk y.w))

theorem HasMixed.fill (h : HasMixed e P) (hg : Runs e g) (hr : HasMixRows e P rs) :
    HasMixRows e P (fun x => (P x).fill (g x) (rs x)) := by
  have hk : Runs e (fun x => ((P x).L (g x)).k) := (h.palette hg).count
  apply hk.byCount _ (fun x => Tiny.size (P x).r (P x).a (g x))
  intro K
  let p := fun x : {x // ((P x).L (g x)).k = K} => x.val
  exact (h.base p (Runs.input _)).fillAt (rs := fun x => rs (p x))
    (hg.reindex p) (hr.reindex p) K (fun x => x.property)

end SAP.Runtime
