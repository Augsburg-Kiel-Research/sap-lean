/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Basic

@[expose] public section

/-!
# Alternating colors at every height threshold

Insert positions in order of decreasing height. A position is left blank
unless another blank is available in the same gap between marked positions.
In that case mark both. Color the marked positions alternately in the
original order. A new pair adds either zero or two to every old marked
rank. Thus old colors persist. At every threshold there is at most one
blank in each gap, and the number of occurrences of one color on any
interval is at most three times the other count plus three.
-/
namespace SAP.Quantitative.Thinning

open Finset

variable {ι : Type} [LinearOrder ι] {s t c : Finset ι} {i j : ι}

def rank (c : Finset ι) (i : ι) := (c.filter (· < i)).card

def Separated (s c : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → ∃ k ∈ c, i < k ∧ k < j

theorem rank_lt {k : ι} (hk : k ∈ c) (hi : i ≤ k) (hj : k < j) : rank c i < rank c j := by
  apply card_lt_card
  have sub : c.filter (· < i) ⊆ c.filter (· < j) := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,(h.trans_le hi).trans hj⟩
  exact (ssubset_iff_of_subset sub).mpr
    ⟨k,mem_filter.mpr ⟨hk,hj⟩,fun h => hi.not_gt (mem_filter.mp h).2⟩

theorem rank_eq (hn : i ∉ c) (hj : i < j)
    (h : ¬∃ k ∈ c, i < k ∧ k < j) : rank c i = rank c j := by
  unfold rank
  congr 1
  ext k
  rw [mem_filter,mem_filter]
  refine ⟨fun hk => ⟨hk.1,hk.2.trans hj⟩,fun hk => ⟨hk.1,?_⟩⟩
  by_contra! hle
  have ne : i ≠ k := fun he => hn (he.symm ▸ hk.1)
  exact h ⟨k,hk.1,hle.lt_of_ne ne,hk.2⟩

theorem Separated.card_le (h : Separated s c) : s.card ≤ c.card+1 := by
  rw [← card_range (c.card+1)]
  refine card_le_card_of_injOn (rank c)
    (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))) ?_
  intro i hi j hj he
  rcases lt_trichotomy i j with hij | hij | hij
  · obtain ⟨k,hk,h₁,h₂⟩ := h i hi j hj hij
    exact ((rank_lt hk h₁.le h₂).ne he).elim
  · exact hij
  · obtain ⟨k,hk,h₁,h₂⟩ := h j hj i hi hij
    exact ((rank_lt hk h₁.le h₂).ne he.symm).elim

theorem insert_marked {a z : ι} (ha : a ∉ s) (hc : c ⊆ s)
    (hz : z ∈ s \ c) (he : rank c a = rank c z) (hi : i ∈ c) :
    rank (insert a (insert z c)) i % 2 = rank c i % 2 := by
  obtain ⟨hz,hzc⟩ := mem_sdiff.mp hz
  have equiv : a < i ↔ z < i := by
    constructor
    · intro h
      by_contra! hh
      have ne : i ≠ z := fun e => hzc (e ▸ hi)
      exact (rank_lt hi h.le (hh.lt_of_ne ne)).ne he
    · intro h
      by_contra! hh
      have ne : i ≠ a := fun e => ha (e ▸ hc hi)
      exact (rank_lt hi h.le (hh.lt_of_ne ne)).ne he.symm
  have hz' : z ∉ c.filter (· < i) := fun h => hzc (mem_filter.mp h).1
  have ha' : a ∉ insert z (c.filter (· < i)) := by
    intro h
    rcases mem_insert.mp h with rfl | hm
    · exact ha hz
    · exact ha (hc (mem_filter.mp hm).1)
  unfold rank
  rw [filter_insert,filter_insert]
  by_cases h : a < i
  · rw [ite_eq_left h,ite_eq_left (equiv.mp h),card_insert_of_notMem ha',
      card_insert_of_notMem hz']
    omega
  · rw [ite_eq_right h,ite_eq_right (mt equiv.mpr h)]

theorem add_position {a : ι} (ha : a ∉ s) (hc : c ⊆ s) (h : Separated (s \ c) c) :
    ∃ c' ⊆ insert a s, c ⊆ c' ∧ Separated (insert a s \ c') c' ∧
      ∀ i ∈ c, rank c' i % 2 = rank c i % 2 := by
  by_cases he : ∃ z ∈ s \ c, rank c a = rank c z
  · obtain ⟨z,hz,he⟩ := he
    refine ⟨insert a (insert z c),?_,(subset_insert _ _).trans (subset_insert _ _),?_,fun _ hi => insert_marked ha hc hz he hi⟩
    · exact insert_subset_iff.mpr ⟨mem_insert_self _ _,insert_subset_iff.mpr
        ⟨mem_insert_of_mem (mem_sdiff.mp hz).1,hc.trans (subset_insert _ _)⟩⟩
    · have sub : insert a s \ insert a (insert z c) ⊆ s \ c := by
        intro x hx
        simp only [mem_sdiff,mem_insert,not_or] at hx
        exact mem_sdiff.mpr ⟨hx.1.resolve_left hx.2.1,hx.2.2.2⟩
      intro i hi j hj hij
      obtain ⟨k,hk,hk'⟩ := h i (sub hi) j (sub hj) hij
      exact ⟨k,mem_insert_of_mem (mem_insert_of_mem hk),hk'⟩
  · refine ⟨c,hc.trans (subset_insert _ _),Subset.refl _,?_,fun _ _ => rfl⟩
    intro i hi j hj hij
    obtain ⟨hi,hic⟩ := mem_sdiff.mp hi
    obtain ⟨hj,hjc⟩ := mem_sdiff.mp hj
    by_contra hn
    have hr := rank_eq hic hij hn
    rcases mem_insert.mp hi with rfl | hi'
    · have hj' := (mem_insert.mp hj).resolve_left hij.ne'
      exact he ⟨j,mem_sdiff.mpr ⟨hj',hjc⟩,hr⟩
    rcases mem_insert.mp hj with rfl | hj'
    · exact he ⟨i,mem_sdiff.mpr ⟨hi',hic⟩,hr.symm⟩
    exact hn (h i (mem_sdiff.mpr ⟨hi',hic⟩) j (mem_sdiff.mpr ⟨hj',hjc⟩) hij)

def above (s : Finset ι) (w : ι → ℚ) (v : ℚ) := s.filter (fun i => v ≤ w i)

theorem mark (s : Finset ι) (w : ι → ℚ) :
    ∃ c ⊆ s, Separated (s \ c) c ∧
      ∀ v, ∃ t ⊆ above s w v, Separated (above s w v \ t) t ∧
        t ⊆ c ∧ ∀ i ∈ t, rank c i % 2 = rank t i % 2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha,hsmall⟩ := exists_min_image s w hs
      obtain ⟨c,hc,hsep,hprev⟩ := ih (s.erase a) (erase_ssubset ha)
      obtain ⟨c',hc',hsub,hsep',hstable⟩ := add_position (notMem_erase a s) hc hsep
      rw [insert_erase ha] at hc' hsep'
      refine ⟨c',hc',hsep',?_⟩
      intro v
      by_cases hv : v ≤ w a
      · have hall : above s w v = s := filter_true_of_mem (fun i hi => hv.trans (hsmall i hi))
        rw [hall]
        exact ⟨c',hc',hsep',Subset.refl _,fun _ _ => rfl⟩
      · have heq : above s w v = above (s.erase a) w v := by
          ext i
          simp only [above,mem_filter,mem_erase]
          exact ⟨fun h => ⟨⟨fun e => hv (e ▸ h.2),h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
        rw [heq]
        obtain ⟨t,ht,ht',htc,hpar⟩ := hprev v
        refine ⟨t,ht,ht',?_,fun i hi => (hstable i (htc hi)).trans (hpar i hi)⟩
        exact htc.trans hsub
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨∅,by simp,by simp [Separated],fun _ => ⟨∅,by simp,by simp [Separated,above],
        by simp,by simp⟩⟩

theorem between {i j : ι} (hi : i ∈ c) (hj : j ∈ c) (hij : i < j)
    (he : rank c i % 2 = rank c j % 2) :
    ∃ k ∈ c, i < k ∧ k < j ∧ rank c k % 2 ≠ rank c i % 2 := by
  let r := c.filter (fun k => i < k)
  have hn : r.Nonempty := ⟨j,mem_filter.mpr ⟨hj,hij⟩⟩
  let k := r.min' hn
  obtain ⟨hk,hik⟩ := mem_filter.mp (r.min'_mem hn)
  have ha : c.filter (· < k) = insert i (c.filter (· < i)) := by
    ext x
    rw [mem_filter,mem_insert,mem_filter]
    constructor
    · rintro ⟨hx,hx'⟩
      rcases lt_trichotomy x i with h | h | h
      · exact Or.inr ⟨hx,h⟩
      · exact Or.inl h
      · exact (hx'.not_ge (min'_le r x (mem_filter.mpr ⟨hx,h⟩))).elim
    · rintro (rfl | ⟨hx,h⟩)
      · exact ⟨hi,hik⟩
      · exact ⟨hx,h.trans hik⟩
  have hr : rank c k = rank c i + 1 := by
    unfold rank
    rw [ha,card_insert_of_notMem (by simp)]
  have hd : rank c k % 2 ≠ rank c i % 2 := by omega
  have hkj : k ≤ j := min'_le r _ (mem_filter.mpr ⟨hj,hij⟩)
  exact ⟨k,hk,hik,hkj.lt_of_ne (fun h => hd (h.symm ▸ he.symm)),hd⟩

def block (s : Finset ι) (a b : ι) := s.filter (fun i => a ≤ i ∧ i ≤ b)

theorem separated_block (a b : ι) (h : Separated (s \ t) t) :
    Separated (block s a b \ block t a b) (block t a b) := by
  intro i hi j hj hij
  obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hnj⟩ := mem_sdiff.mp hj
  obtain ⟨hi,hl⟩ := mem_filter.mp hi
  obtain ⟨hj,hr⟩ := mem_filter.mp hj
  obtain ⟨k,hk,hik,hkj⟩ := h i (mem_sdiff.mpr ⟨hi,fun ht => hni (mem_filter.mpr ⟨ht,hl⟩)⟩)
    j (mem_sdiff.mpr ⟨hj,fun ht => hnj (mem_filter.mpr ⟨ht,hr⟩)⟩) hij
  exact ⟨k,mem_filter.mpr ⟨hk,hl.1.trans hik.le,hkj.le.trans hr.2⟩,hik,hkj⟩

theorem color_count (a b : ι) (z : ℕ) (ht : t ⊆ s) (hsep : Separated (s \ t) t)
    (hpar : ∀ i ∈ t, rank c i % 2 = rank t i % 2) :
    ((block s a b).filter (fun i => rank c i % 2 = z)).card ≤
      3 * ((block s a b).filter (fun i => rank c i % 2 ≠ z)).card + 3 := by
  let keep := fun i => rank c i % 2 = z
  let omitColor := fun i => rank c i % 2 ≠ z
  have h : Separated ((block t a b).filter keep) ((block t a b).filter omitColor) := by
    intro i hi j hj hij
    obtain ⟨hi,hci⟩ := mem_filter.mp hi
    obtain ⟨hj,hcj⟩ := mem_filter.mp hj
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    obtain ⟨hj,hr⟩ := mem_filter.mp hj
    have he : rank t i % 2 = rank t j % 2 := by
      rw [← hpar i hi, ← hpar j hj]
      exact Eq.trans hci (Eq.symm hcj)
    obtain ⟨k,hk,hik,hkj,hd⟩ := between hi hj hij he
    have hk' : omitColor k := fun he' => hd
      ((hpar k hk).symm.trans (Eq.trans he' ((Eq.symm hci).trans (hpar i hi))))
    exact ⟨k,mem_filter.mpr ⟨mem_filter.mpr ⟨hk,hl.1.trans hik.le,hkj.le.trans hr.2⟩,hk'⟩,hik,hkj⟩
  have hs : block t a b ⊆ block s a b := filter_subset_filter _ ht
  have h₁ := (separated_block a b hsep).card_le
  have h₂ := card_sdiff_add_card_eq_card hs
  have h₃ := h.card_le
  have h₄ := card_le_card (filter_subset_filter omitColor hs)
  have h₅ := card_filter_add_card_filter_not (s := block s a b) keep
  have h₆ := card_filter_add_card_filter_not (s := block t a b) keep
  change ((block s a b).filter keep).card ≤ 3*((block s a b).filter omitColor).card+3
  change ((block s a b).filter keep).card + ((block s a b).filter omitColor).card = _ at h₅
  change ((block t a b).filter keep).card + ((block t a b).filter omitColor).card = _ at h₆
  omega

/-- A single two-coloring works for every height threshold and every interval. -/
theorem coloring (s : Finset ι) (w : ι → ℚ) :
    ∃ c : Finset ι, ∀ (a b : ι) (v : ℚ) (z : ℕ),
      ((block (above s w v) a b).filter (fun i => rank c i % 2 = z)).card ≤
      3 * ((block (above s w v) a b).filter (fun i => rank c i % 2 ≠ z)).card + 3 := by
  obtain ⟨c,_,_,hp⟩ := mark s w
  refine ⟨c,fun a b v z => ?_⟩
  obtain ⟨t,ht,hs,_,hpar⟩ := hp v
  exact color_count a b z ht hs hpar

end SAP.Quantitative.Thinning
