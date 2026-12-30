/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSparse

@[expose] public section

/-!
# A sparse orientation of the profile conflicts

For a task taller than a quarter of its lifetime minimum, place its
bottom at that minimum measured down from the ceiling. Charge conflicts
first to tasks seeing the other task at their witness. For a conflict
with neither witness covered, charge the task of smaller minimum.
At most three charges of the first kind and four on each side of the
second kind are possible. Thus 23 colors suffice, without perturbation.
-/
namespace SAP.Quantitative.Rows.Profile
open Finset

variable {ι : Type} [LinearOrder ι]
    (X : Instance ι) (rows : Answer ι)

def slackLeft (i : ι) := width X rows i - X.height i

def Conflict (i j : ι) : Prop :=
  i ≠ j ∧ X.Meet i j ∧ slackLeft X rows i < width X rows j ∧ slackLeft X rows j < width X rows i

def Charge (i j : ι) : Prop :=
  Conflict X rows i j ∧ (X.Active j (witness X rows i) ∨
    (width X rows i ≤ width X rows j ∧ ¬ X.Active i (witness X rows j)))

instance (i j : ι) : Decidable (Conflict X rows i j) := by unfold Conflict; infer_instance

instance (i j : ι) : Decidable (Charge X rows i j) := by unfold Charge; infer_instance

variable {X rows} {i j : ι} {s u : Finset ι}

omit [LinearOrder ι] in
theorem Conflict.charged (h : Conflict X rows i j) : Charge X rows i j ∨ Charge X rows j i := by
  have h' : Conflict X rows j i := ⟨h.1.symm,X.meet_symm h.2.1,h.2.2.symm⟩
  by_cases ha : X.Active j (witness X rows i)
  · exact Or.inl ⟨h,Or.inl ha⟩
  by_cases hb : X.Active i (witness X rows j)
  · exact Or.inr ⟨h',Or.inl hb⟩
  rcases le_total (width X rows i) (width X rows j) with he | he
  · exact Or.inl ⟨h,Or.inr ⟨he,hb⟩⟩
  · exact Or.inr ⟨h',Or.inr ⟨he,ha⟩⟩

theorem at_most_three (h : Load X rows s) (hi : i ∈ s) (hu : u ⊆ s)
    (hn : i ∉ u) (ha : ∀ j ∈ u, X.Active j (witness X rows i))
    (hh : ∀ j ∈ u, slackLeft X rows i < 4*X.height j) : u.card ≤ 3 := by
  by_contra! hgt
  have hne : u.Nonempty := card_pos.mp (by omega)
  have he : ∑ j ∈ insert i u, X.height j ≤ width X rows i := by
    apply h.at_witness (insert_subset hi hu)
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact witness_active X rows _
    · exact ha j hj
  rw [sum_insert hn] at he
  have hl := sum_lt_sum_of_nonempty hne hh
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hl
  have hm := mul_le_mul_of_nonneg_right
    (show (4:ℚ) ≤ u.card by exact_mod_cast (show 4 ≤ u.card by omega))
    (show 0 ≤ slackLeft X rows i from sub_nonneg.mpr (h.height hi))
  unfold slackLeft at hl hm
  linarith only [he,hl,hm]

theorem at_most_four (h : Load X rows s) (hu : u ⊆ s)
    (hh : ∀ j ∈ u, width X rows j < 4*X.height j)
    (hw : ∀ j ∈ u, slackLeft X rows j < width X rows i ∧ width X rows i ≤ width X rows j)
    (ht : u.Nonempty → ∃ j ∈ u, ∀ k ∈ u, X.Active k (witness X rows j)) :
    u.card ≤ 4 := by
  by_cases hn : u.Nonempty
  · obtain ⟨j,hj,ha⟩ := ht hn
    have hc := at_most_three h (hu hj) ((erase_subset j u).trans hu) (notMem_erase j u)
      (fun k hk => ha k (mem_erase.mp hk).2)
      (fun k hk => ((hw j hj).1.trans_le (hw k (mem_erase.mp hk).2).2).trans
        (hh k (mem_erase.mp hk).2))
    rw [card_erase_of_mem hj] at hc
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem degree (h : Load X rows s) (hh : ∀ j ∈ s, width X rows j < 4*X.height j)
    (hi : i ∈ s) : (s.filter (Charge X rows i)).card ≤ 11 := by
  let z := s.filter (Charge X rows i)
  let a := z.filter (fun j => X.Active j (witness X rows i))
  let r := z.filter (fun j => ¬ X.Active j (witness X rows i))
  let l := r.filter (fun j => witness X rows j < X.start i)
  let u := r.filter (fun j => ¬ witness X rows j < X.start i)
  have h₁ (j : ι) (hj : j ∈ z) : j ∈ s ∧ Conflict X rows i j :=
    ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩
  have h₂ (j : ι) (hj : j ∈ r) :
      j ∈ s ∧ X.Meet i j ∧ ¬ X.Active i (witness X rows j) ∧
        slackLeft X rows j < width X rows i ∧ width X rows i ≤ width X rows j := by
    obtain ⟨hj',ha⟩ := mem_filter.mp hj
    obtain ⟨hm,hc,he⟩ := mem_filter.mp hj'
    have hw := he.resolve_left ha
    exact ⟨hm,hc.2.1,hw.2,hc.2.2.2,hw.1⟩
  have hc : a.card ≤ 3 := by
    apply at_most_three h hi (fun j hj => (h₁ j (mem_filter.mp hj).1).1)
    · exact fun hm => (h₁ i (mem_filter.mp hm).1).2.1 rfl
    · exact fun _ hj => (mem_filter.mp hj).2
    · intro j hj
      obtain ⟨hj',hw⟩ := h₁ j (mem_filter.mp hj).1
      exact hw.2.2.1.trans (hh j hj')
  have bound (v : Finset ι) (hv : v ⊆ r)
      (ht : v.Nonempty → ∃ j ∈ v, ∀ k ∈ v, X.Active k (witness X rows j)) :
      v.card ≤ 4 :=
    at_most_four h (fun j hj => (h₂ j (hv hj)).1)
      (fun j hj => hh j (h₂ j (hv hj)).1) (fun j hj => (h₂ j (hv hj)).2.2.2) ht
  have hl : l.card ≤ 4 := by
    apply bound _ (filter_subset _ _)
    intro hn
    obtain ⟨j,hj,he⟩ := exists_max_image l (witness X rows) hn
    refine ⟨j,hj,?_⟩
    intro k hk
    have hm := (h₂ k (mem_filter.mp hk).1).2.1
    exact ⟨(witness_active X rows k).1.trans (he k hk), (mem_filter.mp hj).2.trans hm.1⟩
  have hu : u.card ≤ 4 := by
    apply bound _ (filter_subset _ _)
    intro hn
    obtain ⟨j,hj,he⟩ := exists_min_image u (witness X rows) hn
    refine ⟨j,hj,?_⟩
    intro k hk
    have hm := (h₂ k (mem_filter.mp hk).1).2.1
    have hs : X.stop i ≤ witness X rows j := le_of_not_gt fun h' =>
      (h₂ j (mem_filter.mp hj).1).2.2.1 ⟨le_of_not_gt (mem_filter.mp hj).2,h'⟩
    exact ⟨hm.2.le.trans hs,(he k hk).trans_lt (witness_active X rows k).2⟩
  have e₁ : a.card + r.card = z.card := card_filter_add_card_filter_not _
  have e₂ : l.card + u.card = r.card := card_filter_add_card_filter_not _
  change z.card ≤ _
  omega

end SAP.Quantitative.Rows.Profile
