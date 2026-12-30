/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMarks
public import DSA.Coloring
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Reuse of auxiliary rows

Assign every residual request one row number. In a recursive call, skip row
numbers occurring among inherited requests touching the call. Only a bounded
number of these requests can have holes in their occupation of this time
range. This yields a pointwise upper bound on the number of the highest
occupied row, even across arbitrarily deep chains of recursive calls.
-/

namespace DSA.Box

open Finset

variable {ι : Type} (X : Instance ι)

/-- Labels whose lifetimes intersect the range D. -/
noncomputable def touching (A : Finset ι) (D : ℚ → Prop) : Finset ι := by
  classical
  exact A.filter fun i => ∃ t, D t ∧ X.Active i t

/-- Labels active at some but not all slots of D. -/
noncomputable def changing (A : Finset ι) (D : ℚ → Prop) : Finset ι := by
  classical
  exact (touching X A D).filter fun i => ¬ ∀ t, D t → X.Active i t

def here (A : Finset ι) (t : ℚ) : Finset ι := A.filter fun i => X.Active i t

/-- Only occupied row numbers need to satisfy the height bound. -/
structure Low (R : ℕ) (A : Finset ι) (c : ι → ℕ) : Prop where
  proper : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → X.Meet i j → c i ≠ c j
  bound : ∀ i ∈ A, ∀ t, X.Active i t → c i < (here X A t).card + 3*R

variable {X} {A B C : Finset ι} {D : ℚ → Prop} {R : ℕ} {c : ι → ℕ} {i : ι}

theorem mem_touching :
    i ∈ touching X A D ↔ i ∈ A ∧ ∃ t, D t ∧ X.Active i t := by
  classical
  exact mem_filter

theorem mem_changing :
    i ∈ changing X A D ↔ i ∈ touching X A D ∧ ¬ ∀ t, D t → X.Active i t := by
  classical
  exact mem_filter

theorem here_mono (h : A ⊆ B) (t : ℚ) : here X A t ⊆ here X B t :=
  filter_subset_filter _ h

theorem here_card (X : Instance ι) (A : Finset ι) {t : ℚ} (ht : D t) :
    (touching X A D).card ≤ (here X A t).card + (changing X A D).card := by
  classical
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  by_cases h : ∀ t, D t → X.Active i t
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_touching.mp hi).1,h t ht⟩)
  · exact mem_union_right _ (mem_changing.mpr ⟨hi,h⟩)

theorem Peak.here_le [DecidableEq ι] {ys : List ι} (hp : Peak X R ys) (t : ℚ) :
    (here X ys.toFinset t).card ≤ R := by
  have he : here X ys.toFinset t = (ys.filter (active X t)).toFinset := by
    ext i
    simp [DSA.Box.here, active]
  rw [he]
  exact (List.toFinset_card_le _).trans (hp t)

variable [DecidableEq ι]

theorem Low.extend (hc : Low X R A c) (hd : ∀ i ∈ B, i ∉ A)
    (hin : ∀ i ∈ B, ∀ t, X.Active i t → D t)
    (hv : (changing X A D).card ≤ 2*R) (hp : ∀ t, (here X B t).card ≤ R) :
    ∃ c', Low X R (A ∪ B) c' ∧ ∀ i ∈ A, c' i = c i := by
  let old := touching X A D
  let free := range (old.card + R) \ old.image c
  have hfree : R ≤ free.card := by
    apply le_trans _ (le_card_sdiff _ _)
    rw [card_range]
    have hm : (old.image c).card ≤ old.card := card_image_le
    omega
  obtain ⟨f,hf,hn⟩ := X.coloring B R hp
  let color : ι → ℕ := fun i =>
    if h : i ∈ B then (free.orderEmbOfCardLe hfree) ⟨f i,hf i h⟩ else c i
  have hnew (i : ι) (hi : i ∈ B) : color i ∈ free := by
    simpa [color, hi] using (free.orderEmbOfCardLe_mem hfree ⟨f i,hf i hi⟩)
  have hext (i : ι) (hi : i ∈ A) : color i = c i := by
    have h : i ∉ B := fun hb => hd i hb hi
    simp [color,h]
  have hcross (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ B) (hm : X.Meet i j) :
      color i ≠ color j := by
    obtain ⟨t,hit,hjt⟩ := (X.meet_iff).mp hm
    have ho : i ∈ old := mem_touching.mpr ⟨hi,t,hin j hj _ hjt,hit⟩
    rw [hext i hi]
    exact fun e => (mem_sdiff.mp (hnew j hj)).2 (mem_image.mpr ⟨i,ho,e⟩)
  refine ⟨color, ⟨?_,?_⟩, hext⟩
  · intro i hi j hj hij hm
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · rw [hext i hi, hext j hj]
      exact hc.proper i hi j hj hij hm
    · exact hcross i hi j hj hm
    · exact (hcross j hj i hi (X.meet_symm hm)).symm
    · simp only [color, dite_eq_left hi, dite_eq_left hj]
      intro he
      exact hn i hi j hj hij hm (congrArg Fin.val ((free.orderEmbOfCardLe hfree).injective he))
  · intro i hi t ht
    have hcard := card_le_card (here_mono (X := X) (subset_union_left (s₂ := B) (s₁ := A)) t)
    rcases mem_union.mp hi with hi | hi
    · rw [hext i hi]
      exact (hc.bound i hi t ht).trans_le (Nat.add_le_add_right hcard _)
    · have hlt : color i < old.card + R := mem_range.mp (mem_sdiff.mp (hnew i hi)).1
      have hold : old.card ≤ (here X A t).card + (changing X A D).card :=
        here_card X A (hin i hi t ht)
      omega

/-- Sibling calls may extend the same assignment independently. -/
theorem Low.merge {c₁ c₂ : ι → ℕ} (h₁ : Low X R (A ∪ B) c₁) (h₂ : Low X R (A ∪ C) c₂)
    (he₁ : ∀ i ∈ A, c₁ i = c i) (he₂ : ∀ i ∈ A, c₂ i = c i)
    (hd : ∀ i ∈ B, ∀ j ∈ C, ¬ X.Meet i j) :
    ∃ c', Low X R (A ∪ (B ∪ C)) c' ∧ ∀ i ∈ A, c' i = c i := by
  let color := fun i => if i ∈ A ∪ B then c₁ i else c₂ i
  have heL (i : ι) (hi : i ∈ A ∪ B) : color i = c₁ i := ite_eq_left hi
  have heR (i : ι) (hi : i ∈ A ∪ C) : color i = c₂ i := by
    by_cases h : i ∈ A ∪ B
    · rw [heL i h]
      have hA : i ∈ A := by
        rcases mem_union.mp h with h | h
        · exact h
        rcases mem_union.mp hi with hi | hi
        · exact hi
        exact False.elim (hd i h i hi (X.meet_of_active (X.active_start i) (X.active_start i)))
      rw [he₁ i hA,he₂ i hA]
    · exact ite_eq_right h
  have incL : A ∪ B ⊆ A ∪ (B ∪ C) := union_subset_union (le_refl _) subset_union_left
  have incR : A ∪ C ⊆ A ∪ (B ∪ C) := union_subset_union (le_refl _) subset_union_right
  refine ⟨color, ⟨?_,?_⟩, fun i hi => (heL i (mem_union_left _ hi)).trans (he₁ i hi)⟩
  · intro i hi j hj hij hm
    by_cases h : i ∈ A ∪ B ∧ j ∈ A ∪ B
    · rw [heL i h.1, heL j h.2]
      exact h₁.proper i h.1 j h.2 hij hm
    have h' : i ∈ A ∪ C ∧ j ∈ A ∪ C := by
      have hbc : i ∈ B → j ∈ C → False := fun h k => hd i h j k hm
      have hcb : j ∈ B → i ∈ C → False := fun h k => hd j h i k (X.meet_symm hm)
      simp only [mem_union] at hi hj h ⊢
      tauto
    rw [heR i h'.1,heR j h'.2]
    exact h₂.proper i h'.1 j h'.2 hij hm
  · intro i hi t ht
    by_cases h : i ∈ A ∪ B
    · rw [heL i h]
      exact (h₁.bound i h t ht).trans_le (Nat.add_le_add_right (card_le_card (here_mono incL t)) _)
    · have h' : i ∈ A ∪ C := by
        simp only [mem_union] at hi h ⊢
        tauto
      rw [heR i h']
      exact (h₂.bound i h' t ht).trans_le (Nat.add_le_add_right (card_le_card (here_mono incR t)) _)

end DSA.Box
