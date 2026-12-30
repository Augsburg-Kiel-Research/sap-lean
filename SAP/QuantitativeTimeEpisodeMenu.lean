/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeEpisodeOutput
public import SAP.QuantitativeTimeEpisodeList
public import SAP.QuantitativeTimeSurround
public import SAP.QuantitativeTimeTapeSingles

@[expose] public section

/-! Applying the search at each guessed channel pair, with the two exterior path segments. -/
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
variable {m n : ∀ x, Trim.Scene.Mark (D x).Label}
    {y z : ∀ x, Trim.Scene.Route (D x).Label}
variable {j' : ∀ x, (D x).Label}
variable {v' : ∀ x, Trim.Piece (D x).Label (Trim.Scene.Route (D x).Label)}
    {u : ∀ x, Answer (D x).Label}
    {f : ∀ x, Trim.Scene.Search (D x).Label}

abbrev HasSearch (e : Ω → R) (D : Ω → Source) (s : ∀ x, Finset (D x).Label)
    (f : ∀ x, Trim.Scene.Search (D x).Label) :=
  ∀ {Γ : Type 1} {B : Type} [Code B] (g : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (g y)) → ∀ {a : ∀ y, Trim.Scene (D (g y)).Label},
      HasEpisode z (fun y => D (g y)) a →
      HasBlock z (fun y => casebook (D (g y)) (s (g y)) (a y))
        (fun y => f (g y) (a y))

set_option maxHeartbeats 450000 in
theorem HasEpisode.run (h : HasEpisode e D A) (hd : HasInput e D) (hs : Jobs e D s)
    (hf : HasBlock e (fun x => casebook (D x) (s x) (A x)) (fun x => f x (A x))) :
    Tiles e D (fun x => (A x).run (D x).X (s x) (f x)) := by
  let L := fun x => casebook (D x) (s x) (A x)
  let a := fun x => (A x).start (D x).X (s x)
  let b := fun x => (A x).finish (D x).X (s x)
  let m := fun x => (A x).margin (D x).X (s x)
  let u := fun x => (A x).left.extent (D x).X
  have hh : HasBook e L := h.compile hd hs
  have ha : HasMark e L a := h.start hd hs
  have hb : HasMark e L b := h.finish hd hs
  have hm := h.margin hd hs
  have hw := hh.surround hm.neg (h.left.extent hd) hm ha hb (f := fun x => f x (A x)) @hf
  let v := fun x => (L x).survey.surround (-(m x)) (u x) (m x) (a x) (b x) (f x (A x))
  let c := read v e (fun x => (L x).piece)
  have hc : HasEpisode c (fun y => D y.w) (fun y => A y.w) := h.capture
  have hi : HasPiece c (fun y => L y.w) (fun y => y.item) := Runs.item _ _ _
  exact Scan.mapTo hw _ _ (hc.output hd.capture (s := fun y : Cursor v => s y.w) (v' := fun y : Cursor v => y.item) hi)

theorem sceneMenu (hd : HasInput e D) (hs : Jobs e D s) (hf : HasSearch e D s f) :
    Tiles e D (fun x => Trim.Scene.menu (D x).X (s x) (f x)) := by
  let c := read (fun x => Trim.Scene.guesses (D x).X (s x)) e (fun x => episode (D x))
  have hc : HasEpisode c (fun y => D y.w) (fun y => y.item) := Runs.item _ _ _
  have hh : Jobs c (fun y => D y.w) (fun y => s y.w) := hs.capture
  refine Tiles.checked (Scan.bind (episodes hd hs) _ _ ?_) hd
  refine hc.run hd.capture hh (f := fun y : Cursor (fun x => Trim.Scene.guesses (D x).X (s x)) => f y.w) ?_
  intro Γ B _ g z hz m n hm hn
  exact hf Cursor.w (Runs.input c).fst hc g hz hm hn

end Low

end SAP.Runtime
