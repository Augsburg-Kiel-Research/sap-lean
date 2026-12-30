/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedPair

@[expose] public section

/-! Complete controller verification, including both witness time checks and same-name consistency. -/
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

theorem HasMixArc.good (h : HasMixArc e P b) (hp : HasMixed e P) :
    Runs e (fun x => decide ((P x).C.Good (P x).T (b x))) := by
  unfold Controls.Good
  apply h.frame.both
  intro d
  let c := read (fun x => ((b x).2 d).toList) e (fun x => (P x).item)
  have hc : HasMixed c (fun u => P u.w) := hp.capture
  have ha : HasMixArc c (fun u => P u.w) (fun u => b u.w) := h.capture
  have hj : HasMixItem c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have amt := hj.limit hc
  have addr := hj.address hc (.const d)
  have space := hj.space hc (.const d)
  apply (hc.here hj.job ha.time).conj
  apply (hc.here hj.job hj.witness).conj
  apply ((hj.witness.equal ha.time).imp (amt.equal (ha.frame.scalar hc))).conj
  apply (hc.radius.lt hj.job.height).conj
  apply ((Runs.const 0).le amt).conj
  apply ((((Runs.const Quantitative.Cutoff.e).mul amt).div (.const 2)).le space).conj
  apply ((ha.frame.free hc (.const false)).le addr).conj
  apply ((addr.add hj.job.height).le
    (hc.schedule.data.capacity.sub (ha.frame.free hc (.const true)))).conj
  apply ha.frame.both
  intro t
  let l := fun u : Cursor (fun x => ((b x).2 d).toList) => ((b u.w).2 t).toList
  let z := read l c (fun u => (P u.w).item)
  have hs : HasMixItem z (fun y => P y.w.w) (fun y => y.w.item) := hj.capture
  have ht : HasMixItem z (fun y => P y.w.w) (fun y => y.item) := Runs.item _ _ _
  exact hs.separated ht hc.capture (.const d) (.const t)

end SAP.Runtime
