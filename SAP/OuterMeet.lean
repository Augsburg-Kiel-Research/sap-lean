/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterOld

@[expose] public section

/-! Separation between the two systems of protected objects. -/
namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι}
    {s : Bool → Finset (Place P.X)} {L : List (Place P.X)} {far : Bool}
    {p q i j : Place P.X} {x y : ℚ} (D : Rules P s L far)

include D
theorem Rules.away (hf : far = true) (hp : p ∈ (bands P (s false)).small)
    (hi : i ∈ s true) (hm : P.X.Meet p.val.1 i.val.1) :
    center p < bot i ∨ ceiling (height i) < center p := by
  rcases (D.ok (mem_filter.mp hp).1 hi (by simp)).2 hm with h|h
  · left
    unfold center
    change top p ≤ bot i at h
    unfold top at h
    linarith only [h,positive p]
  · exact .inr (D.narrow _ hp _ hi hm h hf)

theorem Rules.two_regions (hf : far = true) (hp : p ∈ (bands P (s false)).small)
    (hi : i ∈ s true) (hm : P.X.Meet p.val.1 i.val.1) :
    center p ≠ line i ∧ ¬(extended L i (D.mem hi)).Has (center p) := by
  obtain ⟨_,_,ht,hl,hu,_⟩ := D.high hf hi
  have hh : bot i < top i := lt_add_of_pos_right _ (positive i)
  have hc := cap_pos (height i)
  rcases D.away hf hp hi hm with h|h
  · exact ⟨ne_of_lt (by linarith only [h,hh,ht,hl,hc]),fun he =>
      h.not_ge ((le_add_of_nonneg_right (radius_pos L).le).trans he.1)⟩
  · refine ⟨ne_of_gt (hu.trans_lt h),fun he => h.not_ge (he.2.trans ?_)⟩
    exact max_le (by linarith only [hc]) ((sub_le_self _ (radius_pos L).le).trans
      (ht.trans (by linarith only [hc])))

variable (tag : ι ↪ Fin (Fintype.card ι))

theorem Rules.above (hp : p ∈ s false) (hi : i ∈ s true)
    (ha : (Time.body P.X i.val.1).Has (time tag p)) :
    top i ≤ bot p ∧ 4*top i < height p := by
  have act := active (P := P) (j := i) tag D.clock (D.mem hp) ha
  have hs := D.scale _ hp _ hi act
  have hm := (Time.meet P.X _ _).mp ⟨_,private_slot tag (D.clock _ (D.mem hp)),ha⟩
  refine ⟨((D.ok hp hi (by simp)).2 hm).resolve_left ?_,hs⟩
  intro h
  change top p ≤ bot i at h
  unfold top at *
  linarith only [hs,h,floor i,floor p,positive i]

theorem Rules.high_bar (hp : p ∈ s false)
    (hb : (system (s true) far).busy i (time tag p)) :
    ¬(full L p (D.mem hp)).Has (line i) := by
  obtain ⟨_,_,_,j,hj,h,he⟩ := D.high_busy hb
  obtain ⟨ha,hs⟩ := D.above tag hp hj h
  have hh : height j ≤ top j := le_add_of_nonneg_left (floor _)
  intro h'
  rcases min_le_iff.mp h'.1 with ht|ht
  · have hq : bot p ≤ line i := (le_add_of_nonneg_right (radius_pos L).le).trans ht
    linarith only [he,ha,hh,hq,positive j]
  · linarith only [he,hs,hh,ht,positive j]

theorem Rules.direct_bar (hp : p ∈ s false) (hi : i ∈ s true)
    (ha : (Time.body P.X i.val.1).Has (time tag p)) (hb : (vertical L i (D.mem hi)).Has y) :
    ¬(full L p (D.mem hp)).Has y := by
  have hl : y < top i := hb.2.trans_lt (sub_lt_self _ (radius_pos L))
  obtain ⟨ht,hh⟩ := D.above tag hp hi ha
  intro h
  rcases min_le_iff.mp h.1 with h'|h'
  · exact hl.not_ge (ht.trans ((le_add_of_nonneg_right (radius_pos L).le).trans h'))
  · have hn : 0 ≤ top i := add_nonneg (floor _) (positive _).le
    linarith only [hh,hl,h',hn]

end SAP.Outer
