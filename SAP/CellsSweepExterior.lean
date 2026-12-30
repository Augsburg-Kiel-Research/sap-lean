/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepAnchor

@[expose] public section

/-! Every lower trace in a high interval enters by an endpoint. The tests in the interval use the two boundary lists only. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

def High (T : Schedule X m) (L : Scene ι) (R : ℚ) (l u : ℕ) (x : ℚ) :=
  ∀ t, l ≤ t → t ≤ u → x ≤ L.slack T R t

variable {l u : ℕ} {x : ℚ}

theorem exterior (hi : inside T l u i) (hm : X.Meet i j)
    (hj : Here T j t) (ht : t < l ∨ u < t) : enters T l u j := by
  obtain ⟨hl,hu⟩ := (Path.Board.meet_iff T _ _).mpr hm
  exact ⟨hu.trans hi.2,hi.1.trans hl,ht.imp (fun h => hj.1.trans h.le) (fun h => h.le.trans hj.2)⟩

theorem enters.border (h : enters T l u j) : Here T j l ∨ Here T j u :=
  h.2.2.imp (fun e => ⟨e,h.2.1⟩) (fun e => ⟨h.1,e⟩)

theorem High.excludes (h : L.High T R l u x) (ht : L.slack T R t < x) : t < l ∨ u < t := by
  by_contra! h'
  exact ht.not_ge (h _ h'.1 h'.2)

theorem High.tall (h : L.High T R l u x) (hp : L.Physical X R)
    (hi : inside T l u i) (hA : A ∈ L.H) (hm : X.Meet i A) (hv : L.v A < x) :
    enters T l u A := by
  obtain ⟨_,ha,e⟩ := hp.tall_witness T hA
  exact exterior hi hm ha.2 (h.excludes (e.trans_lt hv))

theorem High.floor (h : L.High T R l u x) (hp : L.Physical X R)
    (hi : inside T l u i) (hj : j ∈ L.F) (hm : X.Meet i j) (hu : L.u j < x) :
    enters T l u j := by
  obtain ⟨_,hj',e,_⟩ := hp.floor_witness T hj
  exact exterior hi hm hj'.2 (h.excludes (e.trans_lt hu))

theorem High.no_find (h : L.High T R l u x) (hp : L.Physical X R)
    (hi : inside T l u i) : ¬L.Finds X i x := by
  rw [hp.finds T]
  rintro ⟨_,ht,_,hh⟩
  exact hh.not_ge (h _ (hi.1.trans ht.1) (ht.2.trans hi.2))

theorem High.focus {a : ℕ} {g : ℤ} (h : L.High T R l u (level a g)) (hp : L.Physical X R)
    (hi : inside T l u i) (hq : L.Qualifies X i j) : cutoff a g ≤ X.height j := by
  obtain ⟨_,ht,hq'⟩ := (hp.qualifies T _ _).mp hq
  have hh := h _ (hi.1.trans ht.1) (ht.2.trans hi.2)
  exact le_of_not_gt fun hs => hidden_qualifier hp hs hh hq'

theorem High.restrict {l' u' : ℕ} (h : L.High T R l u x) (hl : l ≤ l') (hu : u' ≤ u) :
    L.High T R l' u' x := fun t h₁ h₂ => h t (hl.trans h₁) (h₂.trans hu)

end Scene
end SAP.Quantitative.Saturation
