/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterSplit
public import SAP.OuterScale

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
open Quantitative.Cutoff (shortCutoff)
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {l u : Finset ι}
    {far col : Bool} {i j : ι}

structure Draw (P : Classes ι) (y : ι → ℝ) (l u : Finset ι) (far col : Bool)
    (t : Finset (Place P.X)) (L : List (Place P.X)) : Prop where
  geom : Geometry P y
  chosen : Chosen P y l u far col
  legal : Legal (Contact.data P.X).ok t
  clock : Clocks L
  member : ∀ p ∈ t, p ∈ L
  slot : ∀ p ∈ t, watch P p.val.1 p.val.2.2
  task : ∀ p ∈ t, p.val.1 ∈ l ∪ u ∨ P.d ≤ height p
  lower : ∀ p ∈ t, p.val.1 ∈ l → (bot p:ℝ) ≤ y p.val.1 ∧
    ((height p:ℝ) ≤ y p.val.1 → height p ≤ bot p) ∧
    P.τ*(inward p+height p/2) ≤ height p ∧ inward p ≤ P.r
  upper : ∀ p ∈ t, p.val.1 ∈ u → P.X.capacity-center p ≤ center p ∧
    P.τ*(inward p+height p/2) ≤ height p ∧ inward p ≤ P.r

variable {t : Finset (Place P.X)} {L : List (Place P.X)} {p q : Place P.X}
    {a : Answer ι} {S G : List ℚ} {ids : List ι}
    (h : Draw P y l u far col t L)

include h

theorem Draw.extra (hp : p ∈ pieces P t true) :
    p ∈ t ∧ p.val.1 ∈ P.S ∧ p.val.1 ∈ l := by
  obtain ⟨hp,hs⟩ := mem_filter.mp hp
  have he : p.val.1 ∈ P.S := of_decide_eq_true hs
  have hl := (h.task p hp).resolve_right (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2
  exact ⟨hp,he,(mem_union.mp hl).resolve_right (fun hu => not_joint he (h.chosen.upper hu))⟩

theorem Draw.ordinary (hp : p ∈ pieces P t false) :
    (p.val.1 ∈ l ∪ u ∧ p.val.1 ∈ P.J) ∨ P.d ≤ height p := by
  obtain ⟨hp,hs⟩ := mem_filter.mp hp
  refine (h.task p hp).imp_left fun hu => ⟨hu,?_⟩
  rcases mem_union.mp hu with hm|hm
  · exact (mem_union.mp (h.chosen.lower hm)).resolve_right (of_decide_eq_false hs)
  · exact h.chosen.upper hm

variable [Fintype ι]

theorem Draw.old (hp : p ∈ (bands P (pieces P t false)).small) :
    p ∈ t ∧ p.val.1 ∈ l ∪ u ∧ p.val.1 ∈ P.J := by
  obtain ⟨hp,hs⟩ := mem_filter.mp hp
  exact ⟨(mem_filter.mp hp).1,(h.ordinary hp).resolve_right (mem_filter.mp hs).2⟩

theorem Draw.witness (hp : p ∈ (bands P (pieces P t false)).small)
    (hq : q ∈ (bands P (pieces P t false)).small) (ha : P.X.Active q.val.1 p.val.2.2) :
    P.τ*height q ≤ height p := by
  obtain ⟨hp,_,hj⟩ := h.old hp
  have hn := h.chosen.near (h.old hq).2.1
  have le := (Classes.room_bounds h.geom.fits hn).1.trans ((h.slot p hp).2 hj _ hn ha)
  exact (mul_le_mul_of_nonneg_left le h.geom.pos.le).trans (mem_filter.mp hj).2.le

end SAP.Outer
