/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimePane
public import SAP.OuterRecover
public import SAP.CostPowers
public import SAP.CostResidue

@[expose] public section

/-! # Extra placement copies for the outer comparison -/
namespace SAP.Runtime
open Contact

open Drawing Outer
set_option synthInstance.maxSize 2048


abbrev Source.copies (D : Source) : Stock (ℚ × Bool) where
  D := D
  I := Copy D.X
  C := Outer.data D.X
  note p := (p.1.val.2.2,p.2)
  inj := by
    intro i j h k l
    exact Prod.ext (Subtype.ext (Prod.ext h (Prod.ext k (Prod.mk.inj l).1))) (Prod.mk.inj l).2

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {l : ∀ x, List (Place (D x).X)} {p : ∀ x, Place (D x).X} {t : Ω → ℚ}

theorem Runs.outerCeiling (h : Runs e t) :
    Runs e (fun x => Outer.ceiling (t x)) := by
  apply (Runs.const ((2:ℚ)^3206)).mul
  apply (h.level.subZ (h.level.modZ (.const 1604))).pow2.congr
  intro x
  apply congrArg Tiny.pow2
  unfold block
  omega

theorem HasPlace.admissible (h : HasPlace e D p) (far : Bool) :
    Runs e (fun x => Outer.admissible far (p x)) := by
  cases far
  · exact h.top.lt ((Runs.const 2).mul h.job.height)
  · exact (h.job.height.le h.bot).conj
      ((((Runs.const 4).mul h.top).le h.job.height.outerCeiling).conj
      (h.snd.snd.equal h.job.start))

theorem HasPlace.copy (h : HasPlace e D p) (b : Bool) :
    HasPoint e (fun x => (D x).copies) (fun x => (p x,b)) :=
  h.job.pair (h.bot.pair (h.snd.snd.pair (.const b)))

theorem HasPlaces.pool (h : HasPlaces e D l) (far : Bool) :
    HasPoints e (fun x => (D x).copies) (fun x => Outer.pool (l x) far) := by
  have hi := HasPlaces.item (D := D) (l := l) (e := e)
  have ht := Scan.filter h (fun _ => Outer.admissible far) (hi.admissible far)
  apply Scan.append
  · apply Scan.mapTo h
    exact hi.copy false
  · apply Scan.mapTo ht
    exact HasPlace.copy (HasPlaces.item (D := D)) true

abbrev HasCopy (e : Ω → R) (D : Ω → Source) (p : ∀ x, Copy (D x).X) :=
  HasPoint e (fun x => (D x).copies) p

theorem HasCopy.place {i : ∀ x, Copy (D x).X} (h : HasCopy e D i) :
    HasPlace e D (fun x => (i x).1) :=
  h.fst.pair (h.snd.fst.pair h.snd.snd.fst)

theorem HasCopy.extra {i : ∀ x, Copy (D x).X} (h : HasCopy e D i) :
    Runs e (fun x => (i x).2) := h.snd.snd.snd

end SAP.Runtime
