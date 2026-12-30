/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeEpisodeBook
public import SAP.QuantitativeTimeChannelOps
public import SAP.RuntimeSceneLists

@[expose] public section

/-! Access to every operation of the channel product in polynomial time. -/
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

open Turing.MultiTapeTM

theorem HasEpisode.compile (h : HasEpisode e D A) (hd : HasInput e D) (hs : Jobs e D s) :
    HasBook e (fun x => casebook (D x) (s x) (A x)) := by
  have ht := h.leftTape hd hs
  have hu := h.rightTape hd hs
  refine ⟨hd,Scan.product (h.left.states ht) (h.right.states hu),?_,?_,?_,?_,?_⟩
  · exact (((PolyBounded.const 2).mul (PathSize.limit ht)).add (.const 1)).add (PathSize.limit hu)
  · intro Γ B _ f z hz l r a b hl hr ha hb
    let d := fun y => D (f y)
    have hc : HasEpisode z d (fun y => A (f y)) := h.base (p := f) hz
    have ha₁ : HasTip z d (fun y => (a y).1) := ha.fst
    have ha₂ : HasTip z d (fun y => (a y).2) := ha.snd
    have hb₁ : HasTip z d (fun y => (b y).1) := hb.fst
    have hb₂ : HasTip z d (fun y => (b y).2) := hb.snd
    exact Scan.product (hc.left.options (ht.pull f hz) hl hr ha₁ hb₁)
      (hc.right.options (hu.pull f hz) hl hr ha₂ hb₂)
  · intro Γ B _ f z hz w hw
    let d := fun y => D (f y)
    have hc : HasEpisode z d (fun y => A (f y)) := h.base (p := f) hz
    have hx : Tiles z d (fun y => (w y).1) := hw.fst
    have hy : Tiles z d (fun y => (w y).2) := hw.snd
    exact (hc.left.pay (ht.pull f hz) hx).add (hc.right.pay (hu.pull f hz) hy)
  · intro Γ B _ f z hz v w hv hw
    let d := fun y => D (f y)
    have hc : HasEpisode z d (fun y => A (f y)) := h.base (p := f) hz
    have hx : Tiles z d (fun y => (v y).1) := hv.fst
    have hy : Tiles z d (fun y => (v y).2) := hv.snd
    have hx' : Tiles z d (fun y => (w y).1) := hw.fst
    have hy' : Tiles z d (fun y => (w y).2) := hw.snd
    exact (hc.left.join (fun y => (A (f y)).L (d y).X (s (f y))) hx hx').pair
      (hc.right.join (fun y => (A (f y)).R (d y).X (s (f y))) hy hy')
  · intro Γ B _ f z hz i l a hi hl ha
    have hc : HasEpisode z (fun y => D (f y)) (fun y => A (f y)) := h.base (p := f) hz
    exact hc.test (hd.base (p := f) hz) (s := fun y => s (f y))
      (hs.base (p := f) hz) (j' := i) hi hl (m := a) ha

end Low

end SAP.Runtime
