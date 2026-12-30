/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeEpisodeSearch
public import SAP.RuntimeTrimNear

@[expose] public section

/-! The near-origin channel search, with a fixed separation constant. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {s : ∀ x, Finset (D x).Label}

theorem closeSearch (hd : HasInput e D) (hs : Jobs e D s) :
    HasSearch e D s (fun x => Trim.Scene.close (D x).X (s x)) := by
  intro Γ₀ B₀ _ g₀ z₀ hz₀ a₀ ha₀ Γ₁ B₁ _ g₁ z₁ hz₁ m₁ n₁ hm₁ hn₁
  refine Low.search (f := fun x => Trim.Scene.close (D x).X (s x)) hd hs ?_
    g₀ hz₀ ha₀ g₁ hz₁ hm₁ hn₁
  intro Γ B _ g z hz a ha hc ht m n hm hn
  have hh := ha.compile hc ht
  have hv := ha.d.values hc ha.p ha.q
  exact hh.near hv (2^300) (ha.left.extent hc) (a := m) (b := n) hm hn

theorem closeMenu (hd : HasInput e D) (hs : Jobs e D s) :
    Tiles e D (fun x => Trim.Scene.menu (D x).X (s x)
      (Trim.Scene.close (D x).X (s x))) :=
  sceneMenu hd hs (closeSearch hd hs)

end Low

end SAP.Runtime
