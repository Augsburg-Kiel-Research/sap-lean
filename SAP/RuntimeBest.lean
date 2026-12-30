/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimePrice
public import SAP.CellsTimeOk

@[expose] public section

/-! # Checking witnesses and choosing the best profit guess -/
namespace SAP.Runtime
open Cells

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}


variable {l : ∀ x, List (D x).Label}


theorem HasConfig.witness (h : HasConfig e D C) :
    HasPicks e D (fun x => (C x).witness) := by
  have hp : HasPicks e D (fun x => (C x).executePath.1) := h.executePath
  apply ((h.ok hp).branch hp (.const [])).congr
  intro x
  simp only [Fixed.Config.witness]
  split <;> rfl

theorem HasConfig.earned (h : HasConfig e D C) :
    Runs e (fun x => (D x).X.value (C x).answer) := by
  let r := read (fun x => (C x).witness) e (fun x => (D x).pick (k x))
  have hi : HasJob r (fun u => D u.w) (fun u => u.item.1) := (Runs.input r).snd.fst
  have prices := Scan.map h.witness (fun x p => (D x).X.profit p.1) hi.profit
  exact prices.sum.congr fun x => (Fixed.Config.profit_eq (C x).witness_ok.1.1).symm

theorem HasConfig.select (h : HasConfig e D C) (hl : HasJobs e D l) :
    HasConfig e D (fun x => (C x).select (l x)) := by
  apply h.selection hl
  intro Γ S _ p r C' g
  exact g.earned

theorem HasConfig.best (h : HasConfig e D C) :
    HasConfig e D (fun x => (C x).best) := h.select h.ids

end SAP.Runtime
