/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTapeData

@[expose] public section

/-! Uniform access to one-sided transitions and objective values. -/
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

structure HasTape (e : Ω → R) (D : Ω → Source)
    (P : ∀ x, Tape (Tile (D x).Label)) : Prop where
  data : HasInput e D
  edges : Tiles e D (fun x => (P x).edges)
  total : Runs e (fun x => (P x).bound)
  start : HasTip e D (fun x => (P x).start)
  cost : ∀ x, (P x).prize = Tile.pay (D x).X
  cut : ∀ {Γ : Type 1} {B : Type} [Code B] (f : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (f y)) → ∀ {i : ∀ y, Tile (D (f y)).Label},
      HasTile z (fun y => D (f y)) i → Runs z (fun y => (P (f y)).limit (i y))
  valid : ∀ {Γ : Type 1} {B : Type} [Code B] (f : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (f y)) → ∀ {i : ∀ y, Tile (D (f y)).Label}
      {a : ∀ y, Option (Tile (D (f y)).Label)}, HasTile z (fun y => D (f y)) i →
      HasTip z (fun y => D (f y)) a → Runs z (fun y => (P (f y)).next (i y) (a y))

namespace HasTape

theorem pull (h : HasTape e D P) (f : Γ → Ω) {z : Γ → B}
    (hz : Runs z (fun y => e (f y))) : HasTape z (fun y => D (f y)) (fun y => P (f y)) where
  data := h.data.base (p := f) hz
  edges := h.edges.base (p := f) hz
  total := h.total.base (p := f) hz
  start := h.start.base (p := f) hz
  cost y := h.cost (f y)
  cut g _ hg := h.cut (f ∘ g) (hz.base (p := g) hg)
  valid g _ hg := h.valid (f ∘ g) (hz.base (p := g) hg)

theorem capture (h : HasTape e D P) {I : Ω → Type} {v : ∀ x, List (I x)}
    {b : ∀ x, I x → B} :
    HasTape (read v e b) (fun u => D u.w) (fun u => P u.w) :=
  h.pull Cursor.w (Runs.input _).fst

theorem pay (h : HasTape e D P) (hw : Tiles e D w) :
    Runs e (fun x => (P x).pay (w x)) := by
  apply (Scan.map hw (fun x => Tile.pay (D x).X) (Tiles.item.charge h.data.capture)).sum.congr
  intro x
  simp only [Tape.pay,h.cost]

theorem limit (h : HasTape e D P) (hi : HasTile e D i) :
    Runs e (fun x => (P x).limit (i x)) :=
  h.cut id (Runs.input _) hi

theorem next (h : HasTape e D P) (hi : HasTile e D i) (ha : HasTip e D a) :
    Runs e (fun x => (P x).next (i x) (a x)) :=
  h.valid id (Runs.input _) hi ha

theorem ends (h : HasTape e D P) :
    Scan e (fun x => (P x).ends) (fun x => tip (D x)) :=
  Scan.cons (Scan.mapTo h.edges _ _ (Runs.item _ _ _).single) (.const [])

end HasTape
end Low

end SAP.Runtime
