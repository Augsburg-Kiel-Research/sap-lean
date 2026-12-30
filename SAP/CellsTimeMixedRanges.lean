/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedMenu

@[expose] public section

/-! Enumerating every contiguous time interval with each pair of boundary states. -/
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

theorem Runs.inits {l : Ω → List A} (h : Runs e l) : Runs e (fun x => (l x).inits) := by
  apply ((h.count.plus (.const 1)).range.select (fun x i => (l x).take i)
    (h.capture.take Runs.slot)).congr
  intro x
  apply List.ext_getElem (by simp)
  intro j hj hk
  simp [List.getElem_inits]

theorem Runs.ranges {m : Ω → ℕ} (h : Runs e m) :
    Scan e (fun x => Levels.ranges (m x)) (fun _ ts => ts.map Fin.val) := by
  apply (Scan.flatMap h.finRange.suffixes.records (fun _ l => l.inits) Runs.slot.inits).congr
  intro x
  dsimp only
  simp only [Levels.ranges,List.map_tails,List.map_inits,List.map_flatMap,List.flatMap_map]

theorem HasMixed.jobs (h : HasMixed e P) :
    Scan e (fun x => Levels.jobs (P x).N)
      (fun x v => (v.1.map Fin.val,(P x).key v.2.1,(P x).key v.2.2)) :=
  h.schedule.times.ranges.product (h.vertices.product h.vertices)

end SAP.Runtime
