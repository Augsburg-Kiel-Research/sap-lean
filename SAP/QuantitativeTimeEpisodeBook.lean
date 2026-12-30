/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeEpisodes
public import SAP.QuantitativeTimeTapeAcyclic
public import SAP.QuantitativeTimeBookAccess

@[expose] public section

/-! A channel pair as a bounded path survey. -/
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

abbrev MarkCode := List TileCode × List TileCode
abbrev RouteCode := List TileCode × List TileCode

abbrev casebook (D : Source) (s : Finset D.Label) (A : Trim.Scene D.Label) :
    Book MarkCode RouteCode where
  D := D
  σ := Trim.Scene.Mark D.Label
  W := Trim.Scene.Route D.Label
  survey := A.D D.X s
  test := A.test D.X s
  key := (tip D).prodMap (tip D)
  path w := (chainCode D w.1,chainCode D w.2)
  limit := 2 * PathSize.cap D (A.L D.X s) + 1 + PathSize.cap D (A.R D.X s)
  bound := by
    intro l r a b w hw
    rw [bits_pair]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (PathSize.path (PathSize.advancing D s A.left true A.l A.e) (C := A.left)
        (l := l) (r := r) (a := a.1) (b := b.1) hw.1)) _)
      (PathSize.path (PathSize.advancing D s A.right false A.r A.f) (C := A.right)
        (l := l) (r := r) (a := a.2) (b := b.2) hw.2)

abbrev HasBoundary (e : Ω → R) (D : Ω → Source) (m : ∀ x, Trim.Scene.Mark (D x).Label) :=
  Runs e (fun x => (tip (D x) (m x).1,tip (D x) (m x).2))
abbrev HasJourney (e : Ω → R) (D : Ω → Source) (w : ∀ x, Trim.Scene.Route (D x).Label) :=
  Runs e (fun x => (chainCode (D x) (w x).1,chainCode (D x) (w x).2))

theorem HasEpisode.relevant (h : HasEpisode e D A) (hs : Jobs e D s)
    (hj : HasJob e D j') :
    Runs e (fun x => decide ((A x).relevant (D x).X (s x) (j' x))) :=
  (hs.has hj).conj ((hj.active h.atTime).conj
    ((h.j.start.le hj.start).conj (hj.stop.le h.k.stop)))

theorem HasTip.avoids (h : HasTip e D a) (hj : HasJob e D j') :
    Runs e (fun x => decide (∀ i ∈ a x, ¬Time.meets (D x).X (j' x) i)) := by
  let c := read (fun x => (a x).toList) e (fun x => tile (D x))
  have hk : HasJob c (fun u => D u.w) (fun u => j' u.w) := hj.capture
  apply (Scan.forallMem h (fun x i => ¬Time.meets (D x).X (j' x) i)
    (Tiles.item.meets hk).compl).congr
  intro x
  simp

theorem HasEpisode.test (h : HasEpisode e D A) (hd : HasInput e D) (hs : Jobs e D s)
    (hj : HasJob e D j') (hl : Runs e l) (hm : HasBoundary e D m) :
    Runs e (fun x => (A x).test (D x).X (s x) (j' x) (l x) (m x)) := by
  have ha : HasTip e D (fun x => (m x).1) := hm.fst
  have hb : HasTip e D (fun x => (m x).2) := hm.snd
  exact (h.relevant hs hj).conj (((Runs.const 0).le hl).conj
    ((hl.le (h.left.extent hd)).conj ((ha.avoids hj).conj (hb.avoids hj))))

end Low

end SAP.Runtime
