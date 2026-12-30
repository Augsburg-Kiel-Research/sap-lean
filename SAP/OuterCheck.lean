/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterDraw

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
open Quantitative.Cutoff (shortCutoff)
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {l u : Finset ι}
    {far col : Bool} {i j : ι}

variable {t : Finset (Place P.X)} {L : List (Place P.X)} {p q : Place P.X}
    {a : Answer ι} {S G : List ℚ} {ids : List ι}
    (h : Draw P y l u far col t L)

include h

theorem Draw.top (hp : p ∈ pieces P t true) :
    Drawing.top p ≤ (2:ℚ)^1600 * height p := by
  obtain ⟨hp,hs,hl⟩ := h.extra hp
  have he := (add_le_add_left (h.lower p hp hl).1 (height p:ℝ)).trans (h.chosen.bounded _ hl hs)
  unfold Drawing.top
  apply Rat.cast_le (K := ℝ) |>.mp
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  exact he

theorem Draw.offer (hp : p ∈ pieces P t true) : admissible far p := by
  have ht := h.top hp
  obtain ⟨hp,hs,hl⟩ := h.extra hp
  have he := (h.chosen.group _ hl hs).1
  have hd := h.lower p hp hl
  cases far
  · have hh := hd.1.trans_lt (lt_of_not_ge (mt he.mpr Bool.false_ne_true))
    have l : bot p < height p := Rat.cast_lt.mp hh
    exact decide_eq_true (show Drawing.top p < 2 * height p by unfold Drawing.top; linarith)
  · exact decide_eq_true (And.intro (hd.2.1 (he.mp rfl)) (And.intro
      ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℚ) ≤ 4)).trans (cap_bound (positive p)).1.le)
      ((h.slot p hp).1 hs)))

theorem Draw.scale (hq : q ∈ pieces P t false) (hp : p ∈ pieces P t true)
    (act : P.X.Active p.val.1 q.val.2.2) : 4*Drawing.top p < height q := by
  have hs := (h.extra hp).2.1
  have hb := mul_le_mul_of_nonneg_left (h.top hp) (by norm_num : (0:ℚ) ≤ 4)
  rw [← mul_assoc] at hb
  apply lt_of_le_of_lt (hb.trans (mul_le_mul_of_nonneg_right four (positive p).le))
  rcases h.ordinary hq with ⟨hu,hj⟩|hl
  · exact h.geom.guard (h.slot q (mem_filter.mp hq).1) act hs hj (h.chosen.long _ hu hj)
  · have ht := h.geom.bound hs
    have hh := P.X.pos p.val.1
    have hv : 0 < (2:ℚ)^3206 * P.X.height p.val.1 := by positivity
    have hr := hv.trans ht
    exact ht.trans (by linarith only [h.geom.gap,hl,hr])

variable [Fintype ι]

theorem Draw.narrow (hq : q ∈ (bands P (pieces P t false)).small)
    (hp : p ∈ pieces P t true) (order : Drawing.top p ≤ bot q) :
    ceiling (height p) < center q := by
  obtain ⟨hq,hm,hj⟩ := h.old hq
  have he := (cap_bound (positive p)).2
  rcases mem_union.mp hm with hl|hu
  · have hb : bot q ≤ Position.unit 3210 * height q := by
      exact_mod_cast ((h.lower q hq hl).1.trans (h.chosen.close _ hl hj))
    have hh : height p ≤ bot q := (le_add_of_nonneg_left (floor p)).trans order
    apply lt_of_le_of_lt (he.trans (mul_le_mul_of_nonneg_left (hh.trans hb) (by positivity)))
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right close_factor (positive q)).trans_le
      (by unfold center; linarith only [floor q])
  · have hq' := (h.upper q hq hu).1
    exact (he.trans_lt (h.geom.bound (h.extra hp).2.1)).trans
      (by linarith only [h.geom.room,hq'])

end SAP.Outer
