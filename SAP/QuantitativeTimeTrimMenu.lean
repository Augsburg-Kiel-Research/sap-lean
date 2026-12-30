/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeNearMenu
public import SAP.QuantitativeTimeFarMenu

@[expose] public section

/-! The complete time-tile menu for the low tall-profit case. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {s : ∀ x, Finset (D x).Label}

theorem trimMenu (hd : HasInput e D) (hs : Jobs e D s) :
    Tiles e D (fun x => Trim.menu (D x).X (s x) (Trim.slabs (D x).X (s x))) :=
  Scan.append (Scan.append (singles hd hs) (closeMenu hd hs)) (slabMenu hd hs)

end Low

end SAP.Runtime
