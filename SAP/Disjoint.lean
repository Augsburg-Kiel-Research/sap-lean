/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Paid

@[expose] public section

/-! Pairwise disjointness of all paid closed segments, including fragments
of a body paid for by a different task. -/
namespace SAP.Contact.Drawing
open Dissection Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι} {t : Finset (Place P.X)}
    {L : List (Place P.X)} {x y : ℚ} {tag : ι ↪ Fin (Fintype.card ι)}

def covers {X : Instance ι} (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι))
    (x y : ℚ) : Bands.Segment (Place X) → Prop
  | .inl p => ∃ hp : p ∈ L, OnBar tag hp x y
  | .inr (p,T) => x ∈ T ∧ y = center p

variable {p q : Place P.X} {T U : Set ℚ}
noncomputable abbrev paid (P : Classes ι) (t : Finset (Place P.X)) :=
  (bands P t).collection t

theorem Layout.bar_fragment (D : Layout P t L) (hp : Sum.inl p ∈ paid P t)
    (hq : Sum.inr (q,T) ∈ paid P t) (h : covers L tag x y (.inl p))
    (k : covers L tag x y (.inr (q,T))) : False := by
  obtain ⟨hl,rfl,hb⟩ := h
  obtain ⟨ht,rfl⟩ := k
  exact D.misses ((bands P t).paid_bar hp) ((bands P t).paid_busy hq ht) hb

theorem Layout.unique (D : Layout P t L) {e f : Bands.Segment (Place P.X)}
    (he : e ∈ paid P t) (hf : f ∈ paid P t) (h : covers L tag x y e)
    (k : covers L tag x y f) : e = f := by
  rcases e with p|⟨p,T⟩ <;> rcases f with q|⟨q,U⟩
  · have hp := (bands P t).paid_bar he
    have hq := (bands P t).paid_bar hf
    obtain ⟨_,hx,_⟩ := h
    obtain ⟨_,hx',_⟩ := k
    by_cases ne : p = q
    · rw [ne]
    exact (distinct tag (D.clock p hp) (D.clock q hq)
      (D.legal p hp q hq ne).1 (hx.symm.trans hx')).elim
  · exact (D.bar_fragment he hf h k).elim
  · exact (D.bar_fragment hf he k h).elim
  · obtain ⟨ht,hy⟩ := h
    obtain ⟨hu,hy'⟩ := k
    by_cases ne : p = q
    · subst q
      obtain ⟨_,_,rfl⟩ := (bands P t).paid_fragment he
      obtain ⟨_,_,rfl⟩ := (bands P t).paid_fragment hf
      rw [Span.same ht hu]
    · have a := (bands P t).paid_busy he ht
      have b := (bands P t).paid_busy hf hu
      have hp : p ∈ t := (mem_filter.mp (Classical.choose_spec a.2).1.1).1
      have hq : q ∈ t := (mem_filter.mp (Classical.choose_spec b.2).1.1).1
      exact (clear (D.member _ hp) (D.member _ hq) (D.legal _ hp _ hq ne)
        (x := x) (y := y) ⟨a.1,hy.symm ▸ middle _⟩ ⟨b.1,hy'.symm ▸ middle _⟩).elim

end SAP.Contact.Drawing
