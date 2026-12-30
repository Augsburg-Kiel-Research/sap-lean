/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedSize
public import SAP.CellsTimeMixedMenu

@[expose] public section

/-! Computing the storage bound without access to any optimum or its addresses. -/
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

theorem HasMixed.panels (h : HasMixed e P) :
    Runs e (fun x => (P x).panels) := by
  let c := read (fun x => (P x).ranks) e (fun _ i => i)
  have hc : HasMixed c (fun y => P y.w) := h.capture
  apply h.ranks.select
  exact hc.schedule.panels hc.radius hc.shift Runs.slot

theorem HasMixed.bound (h : HasMixed e P) (c d : ℕ) :
    Runs e (fun x => (P x).bound c d) :=
  (Runs.const (bits (0 : ℚ))).plus
    (h.schedule.expanded.boxBound Quantitative.Cutoff.η h.panels.length c d)

theorem HasMixed.tableSize (h : HasMixed e P) (c d : ℕ) :
    Runs e (fun x => (P x).tableSize c d) := by
  let scale := fun {n : Ω → ℕ} (ht : Runs e n) => ((Runs.const 2).times ht).plus (.const 1)
  have a := h.schedule.data.num.times (scale ((Runs.const 3).plus (h.bound c d)))
  have v := h.vertices.length
  have b := h.schedule.times.times (scale v)
  have r := (scale v).plus ((scale b).plus a)
  exact (((h.schedule.times.plus (.const 1)).powN 2).times
    ((Scan.count h.vertices).powN 2)).times (scale r)

end SAP.Runtime
