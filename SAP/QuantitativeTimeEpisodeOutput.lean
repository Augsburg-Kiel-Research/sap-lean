/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeEpisodeAccess
public import SAP.QuantitativeTimeTapeBuild

@[expose] public section

/-! Projecting a piece from the paired channels to the original time tile. -/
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

namespace HasEpisode

theorem unroll (h : HasEpisode e D A) (hd : HasInput e D) (hu : HasAnswer e D u) :
    HasAnswer e D (fun x => (A x).unroll (D x).X (u x)) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hc : HasEpisode c (fun y => D y.w) (fun y => A y.w) := h.capture
  have hh : HasAnswer c (fun y => D y.w) (fun y => u y.w) := hu.capture
  have hi : HasJob c (fun y => D y.w) (fun y => y.item) := HasJobs.item
  have ho := hc.left.origin
  exact hd.tab _ ((hh.mark hi).pair ((hc.d.forward.equal (.const true)).branch
    (ho.add (hh.addr hi)) (ho.sub ((hh.addr hi).add hi.height))))

theorem output (h : HasEpisode e D A) (hd : HasInput e D)
    (hv : HasPiece e (fun x => casebook (D x) (s x) (A x)) v') :
    HasTile e D (fun x => (A x).output (D x).X (v' x)) := by
  have hl : Tiles e D (fun x => (v' x).route.1) := hv.fst.fst
  have hr : Tiles e D (fun x => (v' x).route.2) := hv.fst.snd
  have hm := Tiles.build (Scan.append (Scan.reverse hl) hr) hd
  have hh : HasAnswer e D (fun x => (v' x).jobs) := hv.snd
  exact h.l.fst.pair (h.r.fst.pair (join hd hm.jobs (h.unroll hd hh)))

theorem start (h : HasEpisode e D A) (hd : HasInput e D) (hs : Jobs e D s) :
    HasBoundary e D (fun x => (A x).start (D x).X (s x)) :=
  (h.left.initial (h.leftTape hd hs)).pair (h.right.initial (h.rightTape hd hs))

theorem finish (h : HasEpisode e D A) (hd : HasInput e D) (hs : Jobs e D s) :
    HasBoundary e D (fun x => (A x).finish (D x).X (s x)) :=
  (h.left.final (h.leftTape hd hs)).pair (h.right.final (h.rightTape hd hs))

theorem margin (h : HasEpisode e D A) (hd : HasInput e D) (hs : Jobs e D s) :
    Runs e (fun x => (A x).margin (D x).X (s x)) :=
  (hd.capacity.add (h.leftTape hd hs).span).add (h.rightTape hd hs).span

end HasEpisode
end Low

end SAP.Runtime
