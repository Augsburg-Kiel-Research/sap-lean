/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSpine

@[expose] public section

/-!
# Stacking and dangerous neighbors

Stack the ceiling row immediately above its highest overlapping floor
neighbor. If every dangerous neighbor of a small task is on the floor,
then a ceiling interval as wide as the original minimum slack is free
during the entire lifetime of that task.
-/
namespace SAP.Quantitative.Rows
open Finset

variable {ι : Type} (X : Instance ι) (rows : Answer ι)

def stack : Answer ι :=
  ⟨rows.tasks,fun i => if rows.addr i = 0 then 0 else lower X rows i⟩

def HasSlack (i : ι) (b : ℚ) : Prop :=
  ∀ t, X.Active i t → b ≤ slack X rows t

def Dangerous (i j : ι) (b : ℚ) : Prop :=
  j ∈ rows.tasks ∧ X.Meet i j ∧ ∃ t, X.Active j t ∧ slack X rows t < b

def Left (i j : ι) (b : ℚ) : Prop :=
  j ∈ rows.tasks ∧ X.Meet i j ∧ ∃ t, X.Active j t ∧ slack X rows t < b ∧ t < X.start i

def Right (i j : ι) (b : ℚ) : Prop :=
  j ∈ rows.tasks ∧ X.Meet i j ∧ ∃ t, X.Active j t ∧ slack X rows t < b ∧ X.stop i ≤ t

variable {X rows} {i j k : ι} {b t : ℚ}

theorem stack_source (X : Instance ι) (rows : Answer ι) (j : ι) :
    (stack X rows).addr j = 0 ∨
      (rows.addr j ≠ 0 ∧ ∃ i ∈ rows.tasks, X.Meet j i ∧ rows.addr i = 0 ∧
        (stack X rows).addr j = X.height i) := by
  simp only [stack]
  split
  next => exact Or.inl rfl
  next hj =>
    have hm : lower X rows j ∈ insert 0 ((rows.tasks.filter (fun i =>
        X.Meet j i ∧ rows.addr i = 0)).image X.height) := max'_mem _ _
    rcases mem_insert.mp hm with hz | hm
    · exact Or.inl hz
    obtain ⟨i,hi,he⟩ := mem_image.mp hm
    obtain ⟨hi,hji,hz⟩ := mem_filter.mp hi
    exact Or.inr ⟨hj,i,hi,hji,hz,he.symm⟩

theorem Flush.stack_down (hr : Flush X rows) (hj : j ∈ rows.tasks) :
    (stack X rows).addr j ≤ rows.addr j := by
  rcases stack_source X rows j with hz | ⟨hne,i,hi,hm,hl,he⟩
  · rw [hz]; exact Rat.cast_nonneg.mp (hr.valid.bottom j hj)
  · have ne : j ≠ i := fun h => hne (h.symm ▸ hl)
    have hh := hr.valid.pair hj hi ne hm
    rw [he]
    linarith only [hh,(hr.edges j hj).resolve_left hne]

theorem Flush.stacked (hr : Flush X rows) : X.Valid (stack X rows) := by
  have above {i j : ι} (hi : i ∈ rows.tasks) (hm : X.Meet i j)
      (hl : rows.addr i = 0) (hu : rows.addr j ≠ 0) :
      ((stack X rows).addr i:ℝ) + X.height i ≤ (stack X rows).addr j := by
    have hh : X.height i ≤ lower X rows j := le_max' _ _ (mem_insert_of_mem
      (mem_image_of_mem X.height (mem_filter.mpr ⟨hi,X.meet_symm hm,hl⟩)))
    simp only [stack,ite_eq_left hl,ite_eq_right hu,Rat.cast_zero,zero_add]
    exact Rat.cast_le.mpr hh
  constructor
  · intro j _
    apply Rat.cast_nonneg.mpr
    simp only [stack]
    split
    · exact le_rfl
    · exact (limits X rows j).1
  · intro j hj
    exact (add_le_add_left (Rat.cast_le.mpr (hr.stack_down hj)) _).trans (hr.valid.top j hj)
  · intro i hi j hj ne hm
    rcases hr.distinct hi hj ne hm with ⟨hl,hu⟩ | ⟨hu,hl⟩
    · exact Or.inl (above hi hm hl hu)
    · exact Or.inr (above hj (X.meet_symm hm) hl hu)

theorem one_load (hj : j ∈ rows.tasks) (ha : X.Active j t) :
    slack X rows t ≤ X.capacity - X.height j := by
  have hj' : j ∈ live X rows t := mem_filter.mpr ⟨hj,ha⟩
  exact sub_le_sub_left (single_le_sum (f := X.height) (fun i _ => (X.pos i).le) hj') _

theorem HasSlack.height (h : HasSlack X rows i b) (hj : j ∈ rows.tasks)
    (hm : X.Meet i j) : b ≤ X.capacity - X.height j := by
  obtain ⟨_,ai,aj⟩ := X.meet_iff.mp hm
  exact (h _ ai).trans (one_load hj aj)

theorem Dangerous.side (hd : Dangerous X rows i j b) (h : HasSlack X rows i b) :
    Left X rows i j b ∨ Right X rows i j b := by
  obtain ⟨hj,hm,t,ha,hl⟩ := hd
  rcases lt_or_ge t (X.start i) with h' | h'
  · exact Or.inl ⟨hj,hm,t,ha,hl,h'⟩
  · exact Or.inr ⟨hj,hm,t,ha,hl,
      le_of_not_gt (fun he => hl.not_ge (h t ⟨h',he⟩))⟩

variable [LinearOrder ι]

theorem Flush.ceiling_free (hr : Flush X rows) (h : HasSlack X rows i b)
    (hbad : ∀ j, Dangerous X rows i j b → rows.addr j = 0)
    (hj : j ∈ rows.tasks) (hm : X.Meet i j) :
    (stack X rows).addr j + X.height j ≤ X.capacity - b := by
  rcases stack_source X rows j with hz | ⟨hne,k,hk,hjk,hk',he⟩
  · rw [hz]; linarith only [h.height hj hm]
  · have ne : j ≠ k := fun h => hne (h.symm ▸ hk')
    obtain ⟨t,aj,ak⟩ := X.meet_iff.mp hjk
    have hb : b ≤ slack X rows t :=
      le_of_not_gt (fun hl => hne (hbad j ⟨hj,hm,t,aj,hl⟩))
    rw [hr.pair_slack hj hk ne aj ak] at hb
    rw [he]
    linarith only [hb]

theorem Dangerous.spine_mem (hd : Dangerous X rows i j b) (hr : Flush X rows)
    (h : HasSlack X rows i b) : j ∈ spine X rows := by
  by_contra hn
  obtain ⟨hj,hm,t,ha,hl⟩ := hd
  obtain ⟨_,_,_,_,_,hconst⟩ := parent hr (mem_sdiff.mpr ⟨hj,hn⟩)
  obtain ⟨u,ai,aj⟩ := X.meet_iff.mp hm
  have hb := h u ai
  rw [hconst u aj,← hconst t ha] at hb
  exact hl.not_ge hb

theorem left_unique (hr : Flush X rows) (h : HasSlack X rows i b)
    (hj : Left X rows i j b) (hk : Left X rows i k b) : j = k := by
  obtain ⟨hj,hm,u,aj,hu,hl⟩ := hj
  obtain ⟨hk,hn,v,ak,hv,hr'⟩ := hk
  by_contra ne
  have hj' : X.Active j (X.start i) := ⟨aj.1.trans hl.le,hm.1⟩
  have hk' : X.Active k (X.start i) := ⟨ak.1.trans hr'.le,hn.1⟩
  have hs := h _ (X.active_start i)
  rw [hr.pair_slack hj hk ne hj' hk'] at hs
  rcases le_total u v with he | he
  · have aj' : X.Active j v := ⟨aj.1.trans he,hr'.trans hm.1⟩
    rw [hr.pair_slack hj hk ne aj' ak] at hv
    exact hv.not_ge hs
  · have ak' : X.Active k u := ⟨ak.1.trans he,hl.trans hn.1⟩
    rw [hr.pair_slack hj hk ne aj ak'] at hu
    exact hu.not_ge hs

theorem right_unique (hr : Flush X rows) (h : HasSlack X rows i b)
    (hj : Right X rows i j b) (hk : Right X rows i k b) : j = k := by
  obtain ⟨hj,hm,u,aj,hu,hl⟩ := hj
  obtain ⟨hk,hn,v,ak,hv,hr'⟩ := hk
  by_contra ne
  let z := max (X.start i) (max (X.start j) (X.start k))
  have hz : z < X.stop i := max_lt (X.valid i) (max_lt hm.2 hn.2)
  have hj' : X.Active j z :=
    ⟨(le_max_left _ _).trans (le_max_right _ _),(hz.trans_le hl).trans aj.2⟩
  have hk' : X.Active k z :=
    ⟨(le_max_right _ _).trans (le_max_right _ _),(hz.trans_le hr').trans ak.2⟩
  have hs := h z ⟨le_max_left _ _,hz⟩
  rw [hr.pair_slack hj hk ne hj' hk'] at hs
  rcases le_total u v with he | he
  · have ak' : X.Active k u := ⟨(hn.2.trans_le hl).le,he.trans_lt ak.2⟩
    rw [hr.pair_slack hj hk ne aj ak'] at hu
    exact hu.not_ge hs
  · have aj' : X.Active j v := ⟨(hm.2.trans_le hr').le,he.trans_lt aj.2⟩
    rw [hr.pair_slack hj hk ne aj' ak] at hv
    exact hv.not_ge hs

end SAP.Quantitative.Rows
