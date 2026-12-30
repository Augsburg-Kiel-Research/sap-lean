/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeZones
public import SAP.QuantitativeTimeTapeCourse

@[expose] public section

/-! One extremal job and the orientation of its height path. -/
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

def channelCode (D : Source) (C : Channel D.Label) :=
  (C.p,C.q,zoneCode C.d,C.anchor,D.job C.extreme)

abbrev HasChannel (e : Ω → R) (D : Ω → Source) (C : ∀ x, Channel (D x).Label) :=
  Runs e (fun x => channelCode (D x) (C x))

namespace HasChannel

theorem zone (h : HasChannel e D C) :
    HasZone e (fun x => (C x).d) := h.snd.snd.fst

theorem extreme (h : HasChannel e D C) :
    HasJob e D (fun x => (C x).extreme) := h.snd.snd.snd.snd

theorem origin (h : HasChannel e D C) :
    Runs e (fun x => (C x).origin) := h.zone.origin h.fst h.snd.fst

theorem extent (h : HasChannel e D C) (hd : HasInput e D) :
    Runs e (fun x => (C x).extent (D x).X) := h.zone.extent hd h.fst h.snd.fst

theorem upper (h : HasChannel e D C) :
    Runs e (fun x => (C x).upperTest) := by
  have hh := h.snd.snd.snd.fst.equal h.fst
  have hf := h.zone.forward.equal (.const true)
  apply ((h.zone.fst.equal (.const true)).branch (hf.branch hh (.const false))
    (hf.branch (.const true) hh)).congr
  intro x
  simp only [channelCode,Channel.upperTest]
  cases (C x).d <;> rfl

theorem reversed (h : HasChannel e D C) :
    Runs e (fun x => (C x).reversed) := h.upper.equal h.zone.forward

theorem limit (h : HasChannel e D C) (hd : HasInput e D) (hi : HasTile e D i) :
    Runs e (fun x => (C x).limit (D x).X (i x)) :=
  (h.upper.equal (.const true)).branch (h.origin.sub (hi.hi hd)) ((hi.lo hd).sub h.origin)

theorem edges (h : HasChannel e D C) (hd : HasInput e D) (hs : Jobs e D s) :
    Tiles e D (fun x => (C x).list (D x).X (s x)) := by
  let c := read (fun x => Time.edges (D x).X (s x)) e (fun x => tile (D x))
  have hc : HasChannel c (fun u => D u.w) (fun u => C u.w) := h.capture
  have hi : HasTile c (fun u => D u.w) (fun u => u.item) := Tiles.item
  exact Scan.filter (timeEdges hd hs) _ ((hi.meets hc.extreme).imp
    (hi.openAt hd.capture hc.snd.snd.snd.fst))

theorem tape (h : HasChannel e D C) (hd : HasInput e D) (hs : Jobs e D s)
    (rev : Bool) (ht : HasState e D t) (ha : HasTip e D a) :
    HasTape e D (fun x => (C x).tape (D x).X (s x) (direction (D x) rev) (t x) (a x)) := by
  refine makeTape hd rev (h.edges hd hs) ht ha (f := fun x => (C x).limit (D x).X) ?_
  intro Γ B _ g z hz i hi
  have hh : HasChannel z (fun y => D (g y)) (fun y => C (g y)) := h.base (p := g) hz
  exact hh.limit (hd.base (p := g) hz) hi

end HasChannel
end Low

end SAP.Runtime
