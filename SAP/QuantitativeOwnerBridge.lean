/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerEvents

@[expose] public section

/-!
A surviving floor task meets the component of a ceiling request whenever they have a common tall partner and the floor minimum exceeds the component threshold.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}
variable {c : Paint} {mark : ι → Prop} {w : ℚ} {x y : ℤ}

theorem floor_connect (hj : j ∈ Q.selected c) (hu : w ≤ Q.u j)
    (hx : L.atTime j x) (hy : L.atTime j y) :
    Q.Connect (Q.selected c) L w x y := by
  intro t A k hl hr hp
  have ht : L.atTime j t := by unfold Line.atTime at hx hy ⊢; omega
  by_contra! h
  have hh : Q.u j ≤ Q.h j := (ranges (propsF (Q.sub c hj)).1).2.2.2.trans
    (mul_le_of_le_one_left (Q.X.pos j).le (by norm_num))
  have he := hp.other (Q.sub c) (Q.sub c hj) ht ((h.trans_le hu).trans_le hh)
  subst k
  exact h.not_ge (hu.trans (u_le hp.tall hp.pair.1))

theorem Region.start (h : Q.Region c w i j B) (ho : Q.Order (Q.selected c) L i j B)
    (ha : A ∈ Q.H) (hi : L.atTime i x) (hx : L.atTime A x) (hy : L.atTime A y)
    (he : A = B → y ≤ x) : Q.Connect (Q.selected c) L w x y := by
  intro t C k hl hr hp
  have ht : L.atTime A t := by unfold Line.atTime at hx hy ⊢; omega
  have hC := unique ha hp.tall (ht.meet hp.large)
  subst C
  by_contra! hn
  have hh : ¬L.atTime i t := fun ht' => hn.not_ge (h.highEnd.trans (hp.bounds ht'))
  rcases le_total t x with hut|hut
  · have htl : t ≤ L.l i := by unfold Line.atTime at hh hi; omega
    have hu : Q.tallTrace (Q.selected c) L (L.l i) w A :=
      ⟨ht.interval hx htl hi.1,t,k,htl,hp,hn⟩
    exact no_clash (Q.sub c) (L.left _) ho.left hu h.highFloor
      (h.lowEnd.trans h.highEnd) h.highEnd
  · have htr : L.r i ≤ t := by unfold Line.atTime at hh hi; omega
    have he' : L.atTime B (L.r i) := (L.reverse _ _).mp ho.right.1
    have hab := unique ha h.high.1 ((hx.interval ht hi.2 htr).meet he')
    have hz : y ≤ x := he hab
    exact hh (by have : t = x := by omega
                 exact this.symm ▸ hi)

theorem Region.partner (h : Q.Region c w i j B) (ho : Q.Order (Q.selected c) L i j B)
    (hb : mark B) (ha : A ∈ Q.H) (hm : Q.X.Meet i A)
    (hk : k ∈ Q.after L c mark) (hp : Q.Pair A k) (hu : w ≤ Q.u k) :
    Q.Links (Q.selected c) L w i k := by
  obtain ⟨x,hi,hx⟩ := L.common hm
  let y := max (L.l A) (L.l k)
  obtain ⟨h₁,h₂⟩ := (L.meets k A).mp hp.1
  have hy : L.atTime A y := ⟨le_max_left _ _,max_le (L.lr _) h₁⟩
  have hk' : L.atTime k y := ⟨le_max_right _ _,max_le h₂ (L.lr _)⟩
  have he : A = B → y ≤ x := by
    rintro rfl
    exact max_le hx.1 ((marked hk ha hb hp).1.trans hx.1)
  have hc := h.start ho ha hi hx hy he
  intro p q hp' hq
  exact ((connect h.highEnd hp' hi).trans hc).trans
    (floor_connect (Q.after_sub L c mark hk) hu hk' hq)

end Data
end
end SAP.Quantitative.Owner
