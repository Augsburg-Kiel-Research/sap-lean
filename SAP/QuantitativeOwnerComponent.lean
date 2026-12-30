/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerCeiling

@[expose] public section

/-!
Components are defined by the absence of small pair slacks between two slots. Membership is invariant under reversal.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] (Q : Data ι) (F : Finset ι) (L : Line Q.X)
    (w : ℚ)

def Connect (x y : ℤ) := ∀ t A j, min x y ≤ t → t ≤ max x y → Q.PairAt F L t A j →
   w ≤ Q.r A - Q.h j

def Links (i k : ι) :=
  ∀ x y, L.atTime i x → L.atTime k y → Q.Connect F L w x y

variable {Q F L w} {i j k A B : ι} {x y z : ℤ}

theorem Connect.symm (h : Q.Connect F L w x y) : Q.Connect F L w y x := by
  rwa [Connect,min_comm,max_comm]

theorem Connect.trans (h : Q.Connect F L w x y) (g : Q.Connect F L w y z) :
    Q.Connect F L w x z := by
  intro t A j hl hr hp
  rcases (show min x y ≤ t ∧ t ≤ max x y ∨ min y z ≤ t ∧ t ≤ max y z by omega) with ht|ht
  · exact h t A j ht.1 ht.2 hp
  · exact g t A j ht.1 ht.2 hp

theorem Connect.flip (h : Q.Connect F L w x y) : Q.Connect F L.rev w (-x) (-y) := by
  intro t A j hl hr hp
  exact h (-t) A j (by omega) (by omega) (by simpa only [Line.rev_rev] using hp.flip)

theorem Connect.shorten (h : Q.Connect F L w x y) (hl : min x y ≤ z) (hr : z ≤ max x y) :
    Q.Connect F L w x z := by
  intro t A j ha hb hp
  exact h t A j (by omega) (by omega) hp

theorem Connect.mono (h : Q.Connect F L w x y) {v : ℚ} (hv : v ≤ w) :
    Q.Connect F L v x y := fun _ _ _ a b e => hv.trans (h _ _ _ a b e)

theorem connect (hM : w ≤ Q.M F i) (hx : L.atTime i x) (hy : L.atTime i y) :
    Q.Connect F L w x y := by
  intro t A j hl hr hp
  apply hM.trans
  apply hp.bounds
  unfold Line.atTime at hx hy ⊢
  omega

theorem Links.symm (h : Q.Links F L w i k) : Q.Links F L w k i :=
  fun _ _ hx hy => (h _ _ hy hx).symm

theorem Links.flip (h : Q.Links F L w i k) : Q.Links F L.rev w i k := by
  intro x y hx hy
  have he := h _ _ (show L.atTime i (-x) by simpa only [Line.rev_rev] using hx.flip)
    (show L.atTime k (-y) by simpa only [Line.rev_rev] using hy.flip)
  simpa only [neg_neg] using he.flip

theorem Links.of_slot (hi : w ≤ Q.M F i) (hk : w ≤ Q.M F k)
    (hx : L.atTime i x) (hy : L.atTime k y) (hc : Q.Connect F L w x y) :
    Q.Links F L w i k :=
  fun _ _ ha hb => ((connect hi ha hx).trans hc).trans (connect hk hy hb)

theorem Links.of_meet (L : Line Q.X) (hi : w ≤ Q.M F i) (hk : w ≤ Q.M F k)
    (hm : Q.X.Meet i k) : Q.Links F L w i k := by
  obtain ⟨t,h₁,h₂⟩ := L.common hm
  exact of_slot hi hk h₁ h₂ (connect hi h₁ h₁)

variable {v : ℚ}

theorem floorTrace.move (h : Q.floorTrace F L x v j) (hv : v ≤ w)
    (hy : y ≤ x) (hc : Q.Connect F L w x y) : Q.floorTrace F L y v j := by
  obtain ⟨hx,t,A,ht,hp,he⟩ := h
  have hn : t ≤ y := le_of_not_gt fun hu =>
    he.not_ge (hv.trans (hc t A j ((min_le_right _ _).trans hu.le)
      (ht.trans (le_max_left _ _)) hp))
  exact ⟨hp.floor.interval hx hn hy,t,A,hn,hp,he⟩

theorem tallTrace.move (h : Q.tallTrace F L x v A) (hv : v ≤ w)
    (hy : y ≤ x) (hc : Q.Connect F L w x y) : Q.tallTrace F L y v A := by
  obtain ⟨hx,t,j,ht,hp,he⟩ := h
  have hn : t ≤ y := le_of_not_gt fun hu =>
    he.not_ge (hv.trans (hc t A j ((min_le_right _ _).trans hu.le)
      (ht.trans (le_max_left _ _)) hp))
  exact ⟨hp.large.interval hx hn hy,t,j,hn,hp,he⟩

end Data
end
end SAP.Quantitative.Owner
