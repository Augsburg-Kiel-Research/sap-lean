/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePlaceList
public import SAP.CostGrids
public import SAP.CellsTimeSchedule

@[expose] public section

/-! Computing both reflected and ordinary cell positions over a bounded range of signed powers of two. -/
namespace SAP.Runtime
open Cells


open Tiny

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {p : Ω → Place} {c : ∀ x, Fin (palette (r x) (a x) (g x)).card}

abbrev PlaceCode := Bool × ℤ × ℕ
def placeCode (p : Place) : PlaceCode := (p.1,p.2.1,p.2.2.val)

abbrev HasTinyPlace (e : Ω → R) (p : Ω → Place) :=
  Runs e (fun x => placeCode (p x))

theorem HasTinyPlace.width (h : HasTinyPlace e p) :
    Runs e (fun x => Tiny.width (p x)) :=
  (Runs.const trial.ratio).mul ((Runs.const trial.γ).mul h.snd.fst.pow2)

theorem HasTinyPlace.left (h : HasTinyPlace e p) :
    Runs e (fun x => trial.left (p x).2) :=
  ((Runs.const (1-3*trial.γ)).mul h.snd.fst.pow2).add (h.snd.snd.cast.mul h.width)

theorem HasTinyPlace.right (h : HasTinyPlace e p) :
    Runs e (fun x => trial.right (p x).2) :=
  h.left.add h.width

theorem HasTinyPlace.lo (h : HasTinyPlace e p) {C : Ω → ℚ} (hc : Runs e C) :
    Runs e (fun x => Tiny.lo (C x) (p x)) :=
  h.fst.test.branch (hc.sub h.right) h.left

theorem Runs.allPlaces (ha : Runs e a) (hg : Runs e g) :
    Scan e (fun x => Runtime.allPlaces (a x) (g x)) (fun _ => placeCode) := by
  have lower := (hg.first ha).subZ (.const 305)
  have upper := ((hg.addZ (.const 1)).first ha).subZ (.const 306)
  have rows := lower.consecutiveZ upper
  let v := fun x => consecutive (Tiny.first (a x) (g x)-305) (Tiny.first (a x) (g x+1)-306)
  have hr : Scan e (fun x => (v x).product (List.finRange (trial.n+1)))
      (fun _ p => (p.1,p.2.val)) := by
    unfold List.product
    apply Scan.bind rows.records
    apply Scan.mapTo ((Runs.const (trial.n+1)).finRange)
    exact Runs.slot.capture.pair (Runs.item _ _ _)
  unfold Runtime.allPlaces List.product
  apply Scan.bind (Runs.const [false,true]).records
  apply Scan.mapTo hr.capture
  exact Runs.slot.capture.pair (Runs.item _ _ _)

end SAP.Runtime
