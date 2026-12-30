/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTapeClear

@[expose] public section

/-! Zone coordinates and finite endpoint menus. -/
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
variable {C : ∀ x, Channel (D x).Label} {A : ∀ x, Trim.Scene (D x).Label}
    {d : Ω → Zone} {p q : Ω → ℚ}

def zoneCode : Zone → Bool × Bool
  | .left => (true,false)
  | .middleUp => (true,true)
  | .middleDown => (false,false)
  | .right => (false,true)

abbrev HasZone (e : Ω → R) (d : Ω → Zone) := Runs e (fun x => zoneCode (d x))

theorem HasZone.forward (h : HasZone e d) :
    Runs e (fun x => (d x).forward) := by
  apply h.snd.congr
  intro x
  cases d x <;> rfl

theorem HasZone.origin (h : HasZone e d) (hp : Runs e p) (hq : Runs e q) :
    Runs e (fun x => (d x).origin (p x) (q x)) := by
  apply ((h.fst.equal (.const true)).branch hp hq).congr
  intro x
  cases d x <;> rfl

theorem HasZone.extent (h : HasZone e d) (hd : HasInput e D) (hp : Runs e p) (hq : Runs e q) :
    Runs e (fun x => (d x).extent (D x).X (p x) (q x)) := by
  have hm := hq.sub hp
  have hf := h.forward.equal (.const true)
  apply ((h.fst.equal (.const true)).branch (hf.branch hm hp)
    (hf.branch (hd.capacity.sub hq) hm)).congr
  intro x
  cases d x <;> rfl

theorem HasZone.values (h : HasZone e d) (hd : HasInput e D) (hp : Runs e p) (hq : Runs e q) :
    Rationals e (fun x => Zone.values (D x).X (p x) (q x) (d x)) := by
  refine HasSet.insert (Jobs.reals (allJobs hd) _ ?_) (.const 0)
  have ho := h.origin hp hq
  exact ((h.forward.equal (.const true)).capture.branch (Jobs.item.height.sub ho.capture)
    (ho.capture.sub (hd.capacity.capture.sub Jobs.item.height)))

theorem HasZone.possible (h : HasZone e d) (hd : HasInput e D) (hp : Runs e p) (hq : Runs e q) :
    Rationals e (fun x => Trim.possible (D x).X (p x) (q x) (d x)) := by
  have hv : Rationals e (fun x => insert 0 (univ.image (D x).X.height)) :=
    HasSet.insert ((allJobs hd).reals _ Jobs.item.height) (.const 0)
  refine HasSet.insert (HasSet.image hv _ ?_) (h.extent hd hp hq)
  have ho := h.origin hp hq
  exact (h.forward.equal (.const true)).capture.branch
    ((hd.capacity.capture.sub HasSet.item).sub ho.capture) (ho.capture.sub HasSet.item)

end Low

end SAP.Runtime
