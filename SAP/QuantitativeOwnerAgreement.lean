/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerComponent

@[expose] public section

/-!
Two requests in one component have the same obstructions in the same order. No global decomposition into maximal components is required.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}
variable {i' j' B' : ι} {w : ℚ} {c : Paint}

structure Region (Q : Data ι) (c : Paint) (w : ℚ) (i j B : ι) : Prop
    extends Q.Case c i j B where
  lowEnd : β*Q.M (Q.selected c) i ≤ w
  highEnd : w ≤ Q.M (Q.selected c) i
  highFloor : w ≤ Q.h j

theorem Region.same (h : Q.Region c w i j B) (h' : Q.Region c w i' j' B')
    (ho : Q.Order (Q.selected c) L i j B) (ho' : Q.Order (Q.selected c) L i' j' B')
    (hc : Q.Links (Q.selected c) L w i i') : j = j' ∧ B = B' := by
  have hh := hc _ _ (L.left _) (L.left _)
  have he := hc.flip _ _ (L.rev.left _) (L.rev.left _)
  have h₁ := ho.left.move h.lowEnd (min_le_left _ _) (hh.shorten le_rfl min_le_max)
  have h₂ := ho'.left.move h'.lowEnd (min_le_right _ _) (hh.symm.shorten
    (by rw [min_comm]) (by omega))
  have h₃ := ho.right.move h.lowEnd (min_le_left _ _) (he.shorten le_rfl min_le_max)
  have h₄ := ho'.right.move h'.lowEnd (min_le_right _ _) (he.symm.shorten
    (by rw [min_comm]) (by omega))
  refine ⟨?_,unique h.high.1 h'.high.1 (h₃.1.meet h₄.1)⟩
  have hj := Q.sub c h.low.1
  have hj' := Q.sub c h'.low.1
  have hm := h₁.1.meet h₂.1
  by_contra hn
  rcases le_total (Q.h j) (Q.h j') with hx|hx
  · exact h'.low.2.2.2.not_ge ((h'.lowEnd.trans h.highFloor).trans (shorter hj hj' hn hm hx))
  · exact h.low.2.2.2.not_ge ((h.lowEnd.trans h'.highFloor).trans
      (shorter hj' hj (Ne.symm hn) (Q.X.meet_symm hm) hx))

theorem Region.order (h : Q.Region c w i j B) (h' : Q.Region c w i' j' B')
    (ho : Q.Order (Q.selected c) L i j B)
    (hc : Q.Links (Q.selected c) L w i i') :
    Q.Order (Q.selected c) L i' j' B' := by
  rcases h'.toCase.order L with ho'|ho'
  · exact ho'
  have ht := ho'.right
  rw [Line.rev_rev] at ht
  have hh := hc _ _ (L.left _) (L.left _)
  have h₁ := ho.left.move h.lowEnd (min_le_left _ _) (hh.shorten le_rfl min_le_max)
  have h₂ := ht.move h'.lowEnd (min_le_right _ _) (hh.symm.shorten (by rw [min_comm]) (by omega))
  obtain ⟨hp,he⟩ := clash (Q.sub c) h₁ h₂ (h'.lowEnd.trans h.highFloor)
  exact (he.not_ge ((max_le h.lowEnd h'.lowEnd).trans
    (hh _ _ _ le_rfl min_le_max hp))).elim

end Data
end
end SAP.Quantitative.Owner
