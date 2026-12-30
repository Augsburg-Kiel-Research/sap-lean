/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.DrawingBands

@[expose] public section

/-! A witness bar over a fragment forces the witnessing task to be
taller than twice the distance of the fragment to its edge. -/
namespace SAP.Contact.Drawing
open Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι} {t : Finset (Place P.X)}
    {L : List (Place P.X)} {p q : Place P.X} {tag : ι ↪ Fin (Fintype.card ι)}

theorem Layout.scale (D : Layout P t L) (hq : q ∈ t)
    (le : center p ≤ center q) (h : (bands P t).busy p (time tag q)) : 2*inward p < height q := by
  obtain ⟨_,j,hbig,hj⟩ := h
  have hp := hbig.1
  rcases D.cases _ hq with hq'|hlarge
  · have act : P.X.Active j.val.1 q.val.2.2 := by
      obtain ⟨l,hl⟩ := D.clock _ hq
      change (Time.body P.X j.val.1).Has (time tag q) at hj
      rw [time,hl,Time.slot] at hj
      rwa [hl]
    have dir (he : upper q = false) : upper j = false := by
      have hh := of_decide_eq_false he
      have eq : upper p = upper j := hbig.2.2.1
      rw [← eq]
      exact decide_eq_false (by linarith)
    have h₃ : P.τ*height j ≤ height q :=
      D.witness q (mem_filter.mpr ⟨hq,hq'⟩) j hbig.2.1 act dir
    have big : 4/P.τ^2*height p ≤ height j := hbig.2.2.2
    rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos D.pos 2)] at big
    have bound : P.τ*(inward p+height p/2) ≤ height p := D.geometry.band p hp
    apply lt_of_mul_lt_mul_left _ D.pos.le
    linarith only [mul_le_mul_of_nonneg_left h₃ D.pos.le,big,bound,mul_pos D.pos (positive p),positive p]
  · linarith only [hlarge,D.gap,D.outer hp]

theorem Layout.misses (D : Layout P t L) (hq : q ∈ t)
    (h : (bands P t).busy p (time tag q)) :
    ¬(bar L q (D.member _ hq)).Has (center p) := by
  have hp : p ∈ t := (mem_filter.mp (Classical.choose_spec h.2).1.1).1
  intro hb
  by_cases ne : p = q
  · subst p
    exact (D.scale hq le_rfl h).not_ge (inward_floor _)
  have hno : ¬(vertical L q (D.member _ hq)).Has (center p) := by
    intro hy
    exact clear (D.member _ hp) (D.member _ hq) (D.legal p hp q hq ne)
      ⟨h.1,middle _⟩ ⟨private_slot tag (D.clock _ hq),hy⟩
  have hc := outside _ hb hno
  have hh := D.scale hq hc.2.le h
  have he := ceiling q
  unfold top at he
  have c := hc.2
  unfold center at c
  have hm : height q/2 ≤ inward p := le_min hc.1 (by unfold center; linarith)
  linarith

end SAP.Contact.Drawing
