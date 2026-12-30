/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlack

@[expose] public section

/-!
# Positions of dangerous neighbors along the spine

The left and right dangerous neighbors are among the first and last
two touched tasks. Their index difference is at least the number of
touches minus three, and strictly smaller than the number of touches.
-/
namespace SAP.Quantitative.Rows
open Finset

variable {ι : Type} [LinearOrder ι] (X : Instance ι) (rows : Answer ι)

def earlier (j : ι) := (spine X rows).filter (fun k => X.start k < X.start j)

def index (j : ι) := (earlier X rows j).card

def parentIndex (j : ι) :=
  ((spine X rows).filter (fun k => Encloses X k j)).sup (index X rows)

variable {X rows} {i j k : ι} {b : ℚ}

theorem index_mono (hj : j ∈ spine X rows) (hs : X.start j < X.start k) :
    index X rows j < index X rows k := by
  apply card_lt_card
  constructor
  · intro l hl
    obtain ⟨hl,ha⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hl,ha.trans hs⟩
  · intro h
    exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨hj,hs⟩))).2

theorem index_next (hr : Flush X rows) (hj : j ∈ spine X rows)
    (hk : k ∈ spine X rows) (hs : X.start j < X.start k) (hm : X.Meet j k) :
    index X rows k = index X rows j + 1 := by
  have he : earlier X rows k = insert j (earlier X rows j) := by
    ext z
    rw [earlier,mem_filter,mem_insert,earlier,mem_filter]
    constructor
    · rintro ⟨hz,hzk⟩
      by_cases ne : z = j
      · exact Or.inl ne
      · rcases order hz hj ne with hzj | hjz
        · exact Or.inr ⟨hz,hzj.1⟩
        · exact False.elim (consecutive hr hj hz hk hjz.1 hzk hm)
    · rintro (rfl | ⟨hz,hzj⟩)
      · exact ⟨hj,hs⟩
      · exact ⟨hz,hzj.trans hs⟩
  rw [index,index,he,card_insert_of_notMem]
  exact fun h => lt_irrefl _ (mem_filter.mp h).2

theorem parent_index (hr : Flush X rows) (hi : i ∈ rows.tasks)
    (hj : j ∈ spine X rows) (he : Encloses X j i) :
    parentIndex X rows i = index X rows j := by
  refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (mem_filter.mpr ⟨hj,he⟩))
  intro k hk
  obtain ⟨hk,he'⟩ := mem_filter.mp hk
  have eq : k = j := by
    by_cases hki : k = i
    · subst k
      exact (antichain hj hk he).symm
    by_cases hij : i = j
    · subst j
      exact antichain hk hj he'
    exact hr.leaf_neighbor (spine_mem hk) hi (spine_mem hj) hki hij he'
      (X.meet_symm he.meet)
  rw [eq]

theorem self_index (hr : Flush X rows) (hi : i ∈ spine X rows) :
    parentIndex X rows i = index X rows i :=
  parent_index hr (spine_mem hi) hi (Encloses.refl _ _)

theorem index_of_meet (hr : Flush X rows) (hi : i ∈ rows.tasks) (hj : j ∈ rows.tasks)
    (hm : X.Meet i j) :
    parentIndex X rows i = parentIndex X rows j ∨
    (i ∈ spine X rows ∧ j ∈ spine X rows ∧
      (index X rows j = index X rows i + 1 ∨ index X rows i = index X rows j + 1)) := by
  have same {z w : ι} (hz : z ∈ leaves X rows) (hw : w ∈ rows.tasks) (hm : X.Meet z w) :
      parentIndex X rows z = parentIndex X rows w := by
    by_cases he : z = w
    · rw [he]
    obtain ⟨p,hp,_,he',h,_⟩ := parent hr hz
    obtain rfl := h w hw he hm
    exact (parent_index hr (mem_sdiff.mp hz).1 hp he').trans (self_index hr hp).symm
  by_cases he : i = j
  · exact Or.inl (he ▸ rfl)
  by_cases hs : i ∈ spine X rows
  · by_cases ht : j ∈ spine X rows
    · refine Or.inr ⟨hs,ht,?_⟩
      rcases order hs ht he with h | h
      · exact Or.inl (index_next hr hs ht h.1 hm)
      · exact Or.inr (index_next hr ht hs h.1 (X.meet_symm hm))
    · exact Or.inl (same (mem_sdiff.mpr ⟨hj,ht⟩) hi (X.meet_symm hm)).symm
  · exact Or.inl (same (mem_sdiff.mpr ⟨hi,hs⟩) hj hm)

omit [LinearOrder ι] in
theorem Left.danger (h : Left X rows i j b) : Dangerous X rows i j b := by
  obtain ⟨hj,hm,t,ha,hl,_⟩ := h
  exact ⟨hj,hm,t,ha,hl⟩

omit [LinearOrder ι] in
theorem Right.danger (h : Right X rows i j b) : Dangerous X rows i j b := by
  obtain ⟨hj,hm,t,ha,hl,_⟩ := h
  exact ⟨hj,hm,t,ha,hl⟩

theorem danger_order (hr : Flush X rows) (hb : HasSlack X rows i b)
    (hl : Left X rows i j b) (hu : Right X rows i k b) (ne : j ≠ k) :
    X.start j < X.start k := by
  obtain ⟨hj,hm,t,aj,ht,he⟩ := hl
  obtain ⟨hk,_,u,ak,_,he'⟩ := hu
  by_contra! h
  have hz : X.start i < X.stop k := ((X.valid i).trans_le he').trans ak.2
  have ak' : X.Active k t := ⟨h.trans aj.1,he.trans hz⟩
  have hs := hb _ (X.active_start i)
  rw [hr.pair_slack hj hk ne aj ak'] at ht
  rw [hr.pair_slack hj hk ne ⟨aj.1.trans he.le,hm.1⟩ ⟨(h.trans aj.1).trans he.le,hz⟩] at hs
  exact ht.not_ge hs

theorem touched_span (hj : j ∈ touched X rows i) (hk : k ∈ touched X rows i)
    (_hs : X.start j < X.start k) :
    earlier X rows k \ earlier X rows j ⊆ touched X rows i := by
  obtain ⟨hj,hm⟩ := mem_filter.mp hj
  obtain ⟨_,hn⟩ := mem_filter.mp hk
  intro z hz
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hz
  obtain ⟨hz,ha⟩ := mem_filter.mp hu
  have he : X.start j ≤ X.start z := le_of_not_gt fun h => hl (mem_filter.mpr ⟨hz,h⟩)
  have he' : X.stop j ≤ X.stop z := le_of_not_gt fun h => by
    have := antichain hj hz ⟨he,h.le⟩
    exact h.ne (congrArg X.stop this.symm)
  exact mem_filter.mpr ⟨hz,hm.1.trans_le he',ha.trans hn.2⟩

theorem span_size (rows : Answer ι) (hs : X.start j < X.start k) :
    (earlier X rows k \ earlier X rows j).card + index X rows j = index X rows k := by
  apply card_sdiff_add_card_eq_card
  intro z hz
  obtain ⟨hz,ha⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,ha.trans hs⟩

theorem touched_upper (hj : j ∈ touched X rows i) (hk : k ∈ touched X rows i)
    (hs : X.start j < X.start k) :
    index X rows k - index X rows j < (touched X rows i).card := by
  have he : earlier X rows k \ earlier X rows j ⊂ touched X rows i :=
    ⟨touched_span hj hk hs,fun h => lt_irrefl _ (mem_filter.mp (mem_sdiff.mp (h hk)).1).2⟩
  have := card_lt_card he
  have := span_size rows hs
  omega

theorem first_two (hr : Flush X rows) (hb : HasSlack X rows i b)
    (hl : Left X rows i j b) :
    ((touched X rows i).filter (fun z => X.start z < X.start j)).card ≤ 1 := by
  have hj := hl.danger.spine_mem hr hb
  obtain ⟨_,hm,t,aj,_,he⟩ := hl
  apply card_le_one.mpr
  intro z hz w hw
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  obtain ⟨hz,hmz⟩ := mem_filter.mp hz
  obtain ⟨hw,hmw⟩ := mem_filter.mp hw
  by_contra ne
  rcases order hz hw ne with h | h
  · exact consecutive hr hz hw hj h.1 hw'
      ⟨hz'.trans (X.valid j),(aj.1.trans he.le).trans_lt hmz.1⟩
  · exact consecutive hr hw hz hj h.1 hz'
      ⟨hw'.trans (X.valid j),(aj.1.trans he.le).trans_lt hmw.1⟩

theorem last_two (hr : Flush X rows) (hb : HasSlack X rows i b)
    (hu : Right X rows i k b) :
    ((touched X rows i).filter (fun z => X.start k < X.start z)).card ≤ 1 := by
  have hk := hu.danger.spine_mem hr hb
  obtain ⟨_,_,t,ak,_,he⟩ := hu
  apply card_le_one.mpr
  intro z hz w hw
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  obtain ⟨hz,hmz⟩ := mem_filter.mp hz
  obtain ⟨hw,hmw⟩ := mem_filter.mp hw
  by_contra ne
  rcases order hz hw ne with h | h
  · exact consecutive hr hk hz hw hz' h.1
      ⟨hw'.trans (X.valid w),(hmw.2.trans_le he).trans ak.2⟩
  · exact consecutive hr hk hw hz hw' h.1
      ⟨hz'.trans (X.valid z),(hmz.2.trans_le he).trans ak.2⟩

theorem danger_span (hr : Flush X rows) (hb : HasSlack X rows i b)
    (hl : Left X rows i j b) (hu : Right X rows i k b) (ne : j ≠ k) :
    index X rows j < index X rows k ∧
    index X rows k - index X rows j < (touched X rows i).card ∧
    (touched X rows i).card ≤ index X rows k - index X rows j + 3 := by
  have hj := hl.danger.spine_mem hr hb
  have hk := hu.danger.spine_mem hr hb
  have hs := danger_order hr hb hl hu ne
  refine ⟨index_mono hj hs,touched_upper (mem_filter.mpr ⟨hj,hl.2.1⟩)
    (mem_filter.mpr ⟨hk,hu.2.1⟩) hs,?_⟩
  let s := touched X rows i
  let l := s.filter (fun z => X.start z < X.start j)
  let r := s.filter (fun z => X.start k < X.start z)
  let m := earlier X rows k \ earlier X rows j
  have sub : s ⊆ (l ∪ m) ∪ insert k r := by
    intro z hz
    have hz' := (mem_filter.mp hz).1
    by_cases hzj : X.start z < X.start j
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz,hzj⟩))
    by_cases he : z = k
    · exact mem_union_right _ (mem_insert.mpr (Or.inl he))
    rcases order hz' hk he with h | h
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨hz',h.1⟩,fun h => hzj (mem_filter.mp h).2⟩))
    · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨hz,h.1⟩))
  have card : s.card ≤ (l.card + m.card) + (r.card + 1) :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_insert_le _ _)))
  have lc : l.card ≤ 1 := first_two hr hb hl
  have rc : r.card ≤ 1 := last_two hr hb hu
  have mc : m.card + index X rows j = index X rows k := span_size rows hs
  change s.card ≤ _
  omega

end SAP.Quantitative.Rows
