/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTapeOptions
public import SAP.QuantitativeTimeTapeStates

@[expose] public section

/-! Compiling the forward and backward transitions of either time course. -/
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

def direction (D : Source) (rev : Bool) :=
  if rev then (Time.course D.X).back else Time.course D.X

theorem HasTile.origin (h : HasTile e D i) (hd : HasInput e D) (rev : Bool) :
    HasState e D (fun x => (direction (D x) rev).src (i x)) := by
  cases rev
  · exact h.src hd
  · exact h.dst hd

theorem HasTile.destination (h : HasTile e D i) (hd : HasInput e D) (rev : Bool) :
    HasState e D (fun x => (direction (D x) rev).dst (i x)) := by
  cases rev
  · exact h.dst hd
  · exact h.src hd

theorem HasTip.start (ha : HasTip e D a) (hd : HasInput e D) (rev : Bool)
    (ht : HasState e D t) :
    HasState e D (fun x => (direction (D x) rev).start (t x) (a x)) := by
  apply (HasMaybe.elim ha ht (fun x i => stateCode (D x) ((direction (D x) rev).src i))
    (Tiles.item.origin hd.capture rev)).congr
  intro x
  dsimp only [Map.start]
  cases a x <;> rfl

theorem HasTile.next (h : HasTile e D i) (hd : HasInput e D) (rev : Bool)
    (ht : HasState e D t) (ha : HasTip e D a) :
    Runs e (fun x => decide ((direction (D x) rev).dst (i x) =
      (direction (D x) rev).start (t x) (a x))) := by
  apply ((h.destination hd rev).equal (ha.start hd rev ht)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,(stateCode (D x)).injective.eq_iff]

theorem makeTape (hd : HasInput e D) (rev : Bool) (hw : Tiles e D w) (ht : HasState e D t)
    (ha : HasTip e D a) {f : ∀ x, Tile (D x).Label → ℚ}
    (hf : ∀ {Γ : Type 1} {B : Type} [Code B] (p : Γ → Ω) {z : Γ → B},
      Runs z (fun y => e (p y)) → ∀ {i : ∀ y, Tile (D (p y)).Label},
      HasTile z (fun y => D (p y)) i → Runs z (fun y => f (p y) (i y))) :
    HasTape e D (fun x => (direction (D x) rev).tape (w x) (f x) (Tile.pay (D x).X)
      (Tile.ends (D x).X).card (t x) (a x)) := by
  refine ⟨hd,hw,HasSet.card (ends hd),ha,fun _ => rfl,hf,?_⟩
  intro Γ B _ p z hz i j hi hj
  exact hi.next (hd.base (p := p) hz) rev (t := fun y => t (p y)) (ht.base (p := p) hz) hj

end Low

end SAP.Runtime
