/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionList
public import SAP.CellsTimePalette

@[expose] public section

/-! Position palette and unmodified cell coordinates. -/
namespace SAP.Runtime
open Cells



open Position
open Tiny (first)

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {p : Ω → Place} {c : ∀ x, Fin (palette (r x) (a x) (g x)).card}

def positionCode (p : Place) : PlaceCode := (p.1,p.2.1,p.2.2.val)

abbrev HasPositionPlace (e : Ω → R) (p : Ω → Place) :=
  Runs e (fun x => positionCode (p x))

theorem HasPositionPlace.width (h : HasPositionPlace e p) :
    Runs e (fun x => Position.grid.width (p x).2.1) :=
  (Runs.const Position.grid.ratio).mul ((Runs.const Position.grid.γ).mul h.snd.fst.pow2)

theorem HasPositionPlace.left (h : HasPositionPlace e p) :
    Runs e (fun x => Position.grid.left (p x).2) :=
  ((Runs.const (1-3*Position.grid.γ)).mul h.snd.fst.pow2).add (h.snd.snd.cast.mul h.width)

theorem HasPositionPlace.right (h : HasPositionPlace e p) :
    Runs e (fun x => Position.grid.right (p x).2) :=
  h.left.add h.width

theorem Runs.positionPlaces (ha : Runs e a) (hg : Runs e g) :
    Scan e (fun x => Runtime.positionPlaces (a x) (g x)) (fun _ => positionCode) := by
  have lower := ((hg.first ha).scaleZ (.const 256)).subZ (.const 40005)
  have upper := (((hg.addZ (.const 1)).first ha).subZ (.const 306)).scaleZ (.const 256)
  have rows := lower.consecutiveZ upper
  let v := fun x => consecutive (256*Tiny.first (a x) (g x)-40005) (256*(Tiny.first (a x) (g x+1)-306))
  have hr : Scan e (fun x => (v x).product (List.finRange (Position.grid.n+1)))
      (fun _ p => (p.1,p.2.val)) := by
    unfold List.product
    apply Scan.bind rows.records
    apply Scan.mapTo ((Runs.const (Position.grid.n+1)).finRange)
    exact Runs.slot.capture.pair (Runs.item _ _ _)
  unfold Runtime.positionPlaces List.product
  apply Scan.bind (Runs.const [false,true]).records
  apply Scan.mapTo hr.capture
  exact Runs.slot.capture.pair (Runs.item _ _ _)

abbrev HasPositionPalette (e : Ω → R) (r : Ω → ℚ) (a : Ω → ℕ) (g : Ω → ℤ) :=
  Scan e (fun x => List.finRange (palette (r x) (a x) (g x)).card)
    (fun x c => positionCode (Layer.index (r x) (a x) (g x) c).val)

theorem Runs.positionPalette (hr : Runs e r) (ha : Runs e a) (hg : Runs e g) :
    HasPositionPalette e r a g := by
  let s := read (fun x => Runtime.positionPlaces (a x) (g x)) e (fun _ => positionCode)
  have hp : HasPositionPlace s (fun u => u.item) := Runs.item _ _ _
  have hu := Scan.filter (ha.positionPlaces hg) (fun x p => decide (Position.grid.right p.2 ≤ r x))
    (hp.right.le hr.capture)
  apply hu.congr
  intro x
  have he := congrArg (List.map positionCode) (positionIndexList (r x) (a x) (g x))
  rw [List.map_map] at he
  exact he.symm

theorem HasPositionPalette.count (h : HasPositionPalette e r a g) :
    Runs e (fun x => (palette (r x) (a x) (g x)).card) :=
  (Scan.count h).congr fun _ => List.length_finRange

theorem HasPositionPalette.get (h : HasPositionPalette e r a g) (hc : Runs e (fun x => (c x).val)) :
    HasPositionPlace e (fun x => (Layer.index (r x) (a x) (g x) (c x)).val) := by
  apply ((h.atIndex hc).getD (.const default)).congr
  intro x
  simp


end SAP.Runtime
