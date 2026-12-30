/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterCore

@[expose] public section

/-! Full identity segments and the old center fragments. -/
namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι}
    {s : Bool → Finset (Place P.X)} {L : List (Place P.X)} {far : Bool}
    {p q i j : Place P.X} {x y : ℚ} (D : Rules P s L far)

variable (tag : ι ↪ Fin (Fintype.card ι))

omit [DecidableEq ι] in
theorem active (hc : Clocks L) (hp : p ∈ L)
    (hj : (Time.body P.X j.val.1).Has (time tag p)) : P.X.Active j.val.1 p.val.2.2 := by
  obtain ⟨l,hl⟩ := hc _ hp
  rw [time,hl,Time.slot] at hj
  rwa [hl]

include D
theorem Rules.small (hq : q ∈ s false)
    (h : (bands P (s false)).busy p (time tag q)) : 2*inward p < height q := by
  obtain ⟨_,j,hbig,hj⟩ := h
  have hp := hbig.1
  rcases D.old.cases _ hq with hq'|hlarge
  · have act : P.X.Active j.val.1 q.val.2.2 := by
      obtain ⟨l,hl⟩ := D.clock _ (D.mem hq)
      change (Time.body P.X j.val.1).Has (time tag q) at hj
      rw [time,hl,Time.slot] at hj
      rwa [hl]
    have h₃ : P.τ*height j ≤ height q :=
      D.witness q (mem_filter.mpr ⟨hq,hq'⟩) j hbig.2.1 act
    have big : 4/P.τ^2*height p ≤ height j := hbig.2.2.2
    rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos D.old.pos 2)] at big
    have bound : P.τ*(inward p+height p/2) ≤ height p := D.old.geometry.band p hp
    apply lt_of_mul_lt_mul_left _ D.old.pos.le
    linarith only [mul_le_mul_of_nonneg_left h₃ D.old.pos.le,big,bound,mul_pos D.old.pos (positive p),positive p]
  · linarith only [hlarge,D.old.gap,D.old.outer hp]

theorem Rules.old_avoids (hq : q ∈ s false)
    (h : (bands P (s false)).busy p (time tag q)) :
    ¬(full L q (D.mem hq)).Has (center p) := by
  intro hb
  have hp := (mem_filter.mp (Classical.choose_spec h.2).1.1).1
  have hh := D.small tag hq h
  by_cases ne : p = q
  · subst p
    exact hh.not_ge (inward_floor _)
  have no : ¬(vertical L q (D.mem hq)).Has (center p) := fun hy =>
    clear (D.mem hp) (D.mem hq) (D.old.legal _ hp _ hq ne) ⟨h.1,middle _⟩
      ⟨private_slot tag (D.clock _ (D.mem hq)),hy⟩
  have he := Drawing.ceiling q
  unfold top at he
  have lo : height q/2 ≤ center p := by
    rcases min_le_iff.mp hb.1 with h|h
    · have h' : (vertical L q (D.mem hq)).hi < center p := lt_of_not_ge fun e => no ⟨h,e⟩
      exact le_trans (by unfold center; linarith [floor q] : height q/2 ≤ center q)
        ((middle _).2.trans h'.le)
    · exact h
  have hi : height q/2 ≤ P.X.capacity-center p := by
    rcases le_max_iff.mp hb.2 with h|h
    · linarith
    have h' : center p < (vertical L q (D.mem hq)).lo := lt_of_not_ge fun e => no ⟨e,h⟩
    have e := h'.le.trans (middle _).1
    unfold center at e ⊢
    linarith
  linarith only [hh,show height q/2 ≤ inward p from le_min lo hi]

end SAP.Outer
