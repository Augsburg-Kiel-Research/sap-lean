/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeChannels

@[expose] public section

/-! Encoding all ten parameters of a guessed channel pair. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R B : Type} [Code R] [Code B]
    {e : Ω → R} {D : Ω → Source} {s : ∀ x, Finset (D x).Label}
    {A : ∀ x, Trim.Scene (D x).Label}

def episode (D : Source) (A : Trim.Scene D.Label) :=
  (stateCode D A.l,stateCode D A.r,A.t,tip D A.e,tip D A.f,D.job A.j,D.job A.k,
    A.x,A.y,zoneCode A.d)

abbrev HasEpisode (e : Ω → R) (D : Ω → Source) (A : ∀ x, Trim.Scene (D x).Label) :=
  Runs e (fun x => episode (D x) (A x))

namespace HasEpisode

theorem l (h : HasEpisode e D A) : HasState e D (fun x => (A x).l) := h.fst
theorem r (h : HasEpisode e D A) : HasState e D (fun x => (A x).r) := h.snd.fst
theorem atTime (h : HasEpisode e D A) : Runs e (fun x => (A x).t) := h.snd.snd.fst
theorem first (h : HasEpisode e D A) : HasTip e D (fun x => (A x).e) := h.snd.snd.snd.fst
theorem second (h : HasEpisode e D A) : HasTip e D (fun x => (A x).f) := h.snd.snd.snd.snd.fst
theorem j (h : HasEpisode e D A) : HasJob e D (fun x => (A x).j) := h.snd.snd.snd.snd.snd.fst
theorem k (h : HasEpisode e D A) : HasJob e D (fun x => (A x).k) := h.snd.snd.snd.snd.snd.snd.fst
theorem x (h : HasEpisode e D A) : Runs e (fun x => (A x).x) := h.snd.snd.snd.snd.snd.snd.snd.fst
theorem y (h : HasEpisode e D A) : Runs e (fun x => (A x).y) :=
  h.snd.snd.snd.snd.snd.snd.snd.snd.fst
theorem d (h : HasEpisode e D A) : HasZone e (fun x => (A x).d) :=
  h.snd.snd.snd.snd.snd.snd.snd.snd.snd

theorem p (h : HasEpisode e D A) : Runs e (fun x => (A x).p) := h.x.min h.y
theorem q (h : HasEpisode e D A) : Runs e (fun x => (A x).q) := h.x.max h.y
theorem left (h : HasEpisode e D A) : HasChannel e D (fun x => (A x).left) :=
  h.p.pair (h.q.pair (h.d.pair (h.x.pair h.j)))
theorem right (h : HasEpisode e D A) : HasChannel e D (fun x => (A x).right) :=
  h.p.pair (h.q.pair (h.d.pair (h.y.pair h.k)))

theorem leftTape (h : HasEpisode e D A) (hd : HasInput e D) (hs : Jobs e D s) :
    HasTape e D (fun x => (A x).L (D x).X (s x)) :=
  h.left.tape hd hs true h.l h.first

theorem rightTape (h : HasEpisode e D A) (hd : HasInput e D) (hs : Jobs e D s) :
    HasTape e D (fun x => (A x).R (D x).X (s x)) :=
  h.right.tape hd hs false h.r h.second

end HasEpisode
end Low

end SAP.Runtime
