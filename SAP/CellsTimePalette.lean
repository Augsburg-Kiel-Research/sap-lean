/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePlaces
public import SAP.CostBoard

@[expose] public section

/-! The sorted palette supplies all required column coordinates and widths. -/
namespace SAP.Runtime
open Cells


open Tiny

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {p : Ω → Place} {c : ∀ x, Fin (palette (r x) (a x) (g x)).card}

abbrev HasPalette (e : Ω → R) (r : Ω → ℚ) (a : Ω → ℕ) (g : Ω → ℤ) :=
  Scan e (fun x => List.finRange (palette (r x) (a x) (g x)).card)
    (fun x c => placeCode (Layer.index (r x) (a x) (g x) c).val)

theorem Runs.palette (hr : Runs e r) (ha : Runs e a) (hg : Runs e g) :
    HasPalette e r a g := by
  let s := read (fun x => Runtime.allPlaces (a x) (g x)) e (fun _ => placeCode)
  have hp : HasTinyPlace s (fun u => u.item) := Runs.item _ _ _
  have hu := Scan.filter (ha.allPlaces hg) (fun x p => decide (trial.right p.2 ≤ r x))
    (hp.right.le hr.capture)
  apply hu.congr
  intro x
  have he := congrArg (List.map placeCode) (indexList (r x) (a x) (g x))
  rw [List.map_map] at he
  exact he.symm

theorem HasPalette.count (h : HasPalette e r a g) :
    Runs e (fun x => (palette (r x) (a x) (g x)).card) :=
  (Scan.count h).congr fun _ => List.length_finRange

theorem HasPalette.get (h : HasPalette e r a g) (hc : Runs e (fun x => (c x).val)) :
    HasTinyPlace e (fun x => (Layer.index (r x) (a x) (g x) (c x)).val) := by
  apply ((h.atIndex hc).getD (.const default)).congr
  intro x
  simp

theorem HasSchedule.board (h : HasSchedule e D T) (hp : HasPalette e r a g)
    (K : ℕ) (hk : ∀ x, (palette (r x) (a x) (g x)).card = K) :
    HasBoard e D (fun x => Layer.board (T x) (r x) (a x) (g x)) := by
  let v := fun x => List.finRange (palette (r x) (a x) (g x)).card
  let ctx := read v e (fun _ i => i.val)
  have hq : HasPalette ctx (fun u => r u.w) (fun u => a u.w) (fun u => g u.w) := hp.capture
  have hc : Runs ctx (fun u => u.item.val) := Runs.item _ _ _
  have hv := hq.get (c := fun u : Cursor v => u.item) hc
  refine ⟨h.data,h.times,⟨K,hk⟩,h.ids,h.first,h.last,?_,?_⟩
  · apply hp.count.columns
    exact hv.lo h.data.capacity.capture
  · apply hp.count.columns
    exact hv.width

end SAP.Runtime
