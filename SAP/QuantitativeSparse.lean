/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeProfile

@[expose] public section

/-!
# Coloring a graph with bounded outgoing degree

Every induced subgraph has average degree at most twice the bound.
Greedily undo the deletion of a low-degree vertex at each step.
-/
namespace SAP.Quantitative.Sparse
open Finset

variable {ι : Type} [LinearOrder ι]
  {s : Finset ι} {d : ℕ} (R : ι → ι → Prop) [DecidableRel R]

def adj (s : Finset ι) (i : ι) := (s.filter (R i)) ∪ (s.filter (fun j => R j i))

theorem mem_adj {i j : ι} : j ∈ adj R s i ↔ j ∈ s ∧ (R i j ∨ R j i) := by
  simp [adj,← and_or_left]

theorem low (hs : s.Nonempty) (h : ∀ i ∈ s, (s.filter (R i)).card ≤ d) :
    ∃ i ∈ s, (adj R s i).card ≤ 2*d := by
  have he : (∑ i ∈ s, (s.filter (fun j => R j i)).card) =
      ∑ i ∈ s, (s.filter (R i)).card := by
    simp only [card_eq_sum_ones,sum_filter]
    exact sum_comm
  apply exists_le_of_sum_le hs
  calc
    _ ≤ ∑ i ∈ s, ((s.filter (R i)).card + (s.filter (fun j => R j i)).card) :=
      sum_le_sum fun _ _ => card_union_le _ _
    _ = ∑ i ∈ s, ((s.filter (R i)).card + (s.filter (R i)).card) := by
      rw [sum_add_distrib,he,sum_add_distrib]
    _ ≤ _ := sum_le_sum fun i hi => by rw [two_mul]; exact Nat.add_le_add (h i hi) (h i hi)

theorem color (h : ∀ i ∈ s, (s.filter (R i)).card ≤ d) :
    ∃ f : ι → Fin (2*d+1), ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j → f i ≠ f j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨i,hi,hl⟩ := low R hn h
      obtain ⟨f,hf⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => (card_le_card (filter_subset_filter _ (erase_subset i s))).trans
          (h j (mem_erase.mp hj).2))
      have hc : ((adj R s i).image f).card < (univ : Finset (Fin (2*d+1))).card := by
        rw [card_univ,Fintype.card_fin]
        exact Nat.lt_succ_of_le (card_image_le.trans hl)
      obtain ⟨c,_,hu⟩ := exists_mem_notMem_of_card_lt_card hc
      refine ⟨fun j => if j = i then c else f j,?_⟩
      intro j hj k hk ne he
      dsimp only
      by_cases hji : j = i
      · subst j
        rw [ite_eq_left rfl,ite_eq_right ne.symm]
        exact fun e => hu (mem_image.mpr ⟨k,(mem_adj R).mpr ⟨hk,Or.inl he⟩,e.symm⟩)
      by_cases hki : k = i
      · subst k
        rw [ite_eq_right hji,ite_eq_left rfl]
        exact fun e => hu (mem_image.mpr ⟨j,(mem_adj R).mpr ⟨hj,Or.inr he⟩,e⟩)
      rw [ite_eq_right hji,ite_eq_right hki]
      exact hf j (mem_erase.mpr ⟨hji,hj⟩) k (mem_erase.mpr ⟨hki,hk⟩) ne he
    · exact ⟨fun _ => 0,fun _ h => False.elim (hn ⟨_,h⟩)⟩

theorem independent (X : Instance ι) (h : ∀ i ∈ s, (s.filter (R i)).card ≤ d) :
    ∃ u ⊆ s, X.value s ≤ ((2*d+1:ℕ):ℚ)*X.value u ∧
      ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬ R i j := by
  obtain ⟨f,hf⟩ := color R h
  let value (c : Fin (2*d+1)) := X.value (s.filter (fun i => f i = c))
  obtain ⟨c,_,hc⟩ := exists_max_image univ value univ_nonempty
  have he : ∑ k, value k = X.value s := sum_fiberwise s f X.profit
  have hh := sum_le_sum hc
  rw [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  refine ⟨_,filter_subset _ _,hh,?_⟩
  intro i hi j hj ne he
  obtain ⟨hi,he₁⟩ := mem_filter.mp hi
  obtain ⟨hj,he₂⟩ := mem_filter.mp hj
  exact hf i hi j hj ne he (he₁.trans he₂.symm)

end SAP.Quantitative.Sparse
