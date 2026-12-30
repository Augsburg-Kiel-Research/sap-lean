/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeEpisodeSearch
public import SAP.QuantitativeTimeSlabRoute
public import SAP.CostBroadSolve

@[expose] public section

/-! The remaining channel search with the narrow-window and wide-window solvers. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {s : ∀ x, Finset (D x).Label}

theorem slabSearch (hd : HasInput e D) (hs : Jobs e D s) :
    HasSearch e D s (fun x => Trim.slabs (D x).X (s x)) := by
  intro Γ₀ B₀ _ g₀ z₀ hz₀ a₀ ha₀ Γ₁ B₁ _ g₁ z₁ hz₁ m₁ n₁ hm₁ hn₁
  refine Low.search (f := fun x => Trim.slabs (D x).X (s x)) hd hs ?_
    g₀ hz₀ ha₀ g₁ hz₁ hm₁ hn₁
  intro Γ B _ g z hz a ha hc ht m n hm hn
  have hh := ha.compile hc ht
  have hv := ha.d.values hc ha.p ha.q
  have hu := ha.d.possible hc ha.p ha.q
  have hw := HasSet.union hv hu
  have hr := ha.left.extent hc
  refine hh.slabPair hu hw hr (a := m) (b := n) hm hn ?_
  intro Γ' R' _ p t hp i hi
  exact (hh.pull p hp).broad (hr.base (p := p) hp) hi (hw.base (p := p) hp)

theorem slabMenu (hd : HasInput e D) (hs : Jobs e D s) :
    Tiles e D (fun x => Trim.Scene.menu (D x).X (s x)
      (Trim.slabs (D x).X (s x))) :=
  sceneMenu hd hs (slabSearch hd hs)

end Low

end SAP.Runtime
