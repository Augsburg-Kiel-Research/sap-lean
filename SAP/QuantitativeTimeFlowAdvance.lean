/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowNext

@[expose] public section

/-! Producing the next segment row from the previous one. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {F : Ω → Flow A}
    {i j : ∀ x, (F x).E}
    {s t : ∀ x, Option (F x).E} {n : Ω → ℤ}
    {l : ∀ x, List (F x).E} {v : ∀ x, (F x).Sol}
    {b : ∀ x, Option (F x).Sol} {g : ∀ x, (F x).Table}

variable [DecidableEq A]
open Rows.Bands

attribute [local irreducible] Layers.next

theorem HasFlow.next (h : HasFlow e F) (hg : HasStore e F g)
    (hSafe : ∀ x, ∃ r, (F x).L.Safe r (g x)) (hn : Runs e n)
    (hl : ∀ x, 0 ≤ lo (F x).D.X (n x)) :
    HasStore e F (fun x => (F x).L.next (n x) (hl x) (g x)) := by
  let c := visitPairs e F
  let d := fun u : Cursor (fun x => (F x).pairs) => F u.w
  have hc : HasFlow c d := h.capture
  have hg' : HasStore c d (fun u => g u.w) := hg.capture
  have hs : HasEnd c d (fun u => u.item.1) := HasEnd.left
  have ht : HasEnd c d (fun u => u.item.2) := HasEnd.right
  have hn' : Runs c (fun u => n u.w) := hn.capture
  have he := hc.entry hg' (fun u => hSafe u.w) hs ht hn' (fun u => hl u.w)
  exact h.write (fun x => (F x).L.next (n x) (hl x) (g x)) he

end Low

end SAP.Runtime
