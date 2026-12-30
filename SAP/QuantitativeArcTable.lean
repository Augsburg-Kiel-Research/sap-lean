/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeArc

@[expose] public section

/-!
# Optimizing the path and its witnessed rectangles together

An additive bonus prioritizes the number of distinct layers before
the actual reward. This enforces a complete path without imposing
any sign condition on the arc rewards. The resulting recurrence has
one quadratic table over arc candidates.
-/
namespace SAP.Quantitative.Path
open Finset Dissection
attribute [local irreducible] Separator.choose
variable {α σ : Type} [LinearOrder α] [DecidableEq σ]
    (c : α → Arc σ) (w : α → ℚ) (s : Finset α)

def Legal (s : Finset α) := Dissection.Legal (fun i j => (c i).OK (c j)) s

def Full (n : ℕ) (s : Finset α) :=
  Legal c s ∧ s.image (fun i => (c i).time) = range n

def bonus := 2 * (∑ i ∈ s, |w i|) + 1

def select := (Arc.separator c).choose (fun i => bonus w s + w i) s

variable {c s} {u v : Finset α} {n : ℕ}

omit [LinearOrder α] [DecidableEq σ] in
theorem Legal.inj (h : Legal c u) : Set.InjOn (fun i => (c i).time) u := by
  intro i hi j hj he
  exact by_contra (fun hn => (h i hi j hj hn).diff he)

omit [LinearOrder α] [DecidableEq σ] in
theorem Full.size (h : Full c n u) : u.card = n := by
  rw [← card_image_of_injOn h.1.inj,h.2,card_range]

omit [LinearOrder α] [DecidableEq σ] in
theorem Legal.size (h : Legal c u) (ht : ∀ i ∈ u, (c i).time < n) :
    u.card ≤ n ∧ (n ≤ u.card → Full c n u) := by
  have he : u.image (fun i => (c i).time) ⊆ range n := by
    intro t ht'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht'
    exact mem_range.mpr (ht i hi)
  have hc := card_le_card he
  rw [card_range,card_image_of_injOn h.inj] at hc
  exact ⟨hc,fun h' => ⟨h,eq_of_subset_of_card_le he
    (by rw [card_range,card_image_of_injOn h.inj]; exact h')⟩⟩

omit [LinearOrder α] in
theorem weight_bound (hu : u ⊆ s) :
    |u.sum w| ≤ ∑ i ∈ s, |w i| :=
  (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => abs_nonneg (w i)))

omit [LinearOrder α] in
theorem count_first (hu : u ⊆ s) (hv : v ⊆ s)
    (h : (∑ i ∈ u, (bonus w s + w i)) ≤ ∑ i ∈ v, (bonus w s + w i)) :
    u.card ≤ v.card ∧ (v.card ≤ u.card → u.sum w ≤ v.sum w) := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have hb : 0 ≤ bonus w s := add_nonneg (mul_nonneg (by norm_num)
    (sum_nonneg (fun _ _ => abs_nonneg _))) zero_le_one
  constructor
  · by_contra! hlt
    have hh : (v.card:ℚ)+1 ≤ u.card := by exact_mod_cast hlt
    have hh' := mul_le_mul_of_nonneg_right hh hb
    unfold bonus at h hh'
    linarith only [h,hh',(abs_le.mp (weight_bound w hu)).1,(abs_le.mp (weight_bound w hv)).2]
  · intro hc
    exact le_of_add_le_add_left (h.trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hb) _))

theorem select_spec (ht : ∀ i ∈ s, (c i).time < n) (hu : u ⊆ s) (hf : Full c n u) :
    select c w s ⊆ s ∧ Full c n (select c w s) ∧ u.sum w ≤ (select c w s).sum w := by
  obtain ⟨hv,hl,hb⟩ := (Arc.separator c).choose_spec (fun i => bonus w s + w i) s
  have he := count_first w hu hv (hb _ hu hf.1)
  have hc : Legal c (select c w s) := hl
  obtain ⟨h₁,h₂⟩ := hc.size (fun i hi => ht i (hv hi))
  rw [← hf.size] at h₁
  exact ⟨hv,h₂ (hf.size ▸ he.1),he.2 h₁⟩

namespace Full

variable (h : Full c n u)
include h

omit [LinearOrder α] [DecidableEq σ] in
theorem exists_layer (t : Fin n) : (u.filter (fun i => (c i).time = t.val)).Nonempty := by
  have ht := mem_range.mpr t.isLt
  rw [← h.2] at ht
  obtain ⟨i,hi,he⟩ := mem_image.mp ht
  exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩

def atLayer (t : Fin n) := (u.filter (fun i => (c i).time = t.val)).min' (h.exists_layer t)

omit [DecidableEq σ] in
theorem at_spec (t : Fin n) :
    h.atLayer t ∈ u ∧ (c (h.atLayer t)).time = t.val :=
  mem_filter.mp (min'_mem _ _)

omit [DecidableEq σ] in
theorem connected (i j : Fin n) (he : i.val + 1 = j.val) :
    (c (h.atLayer i)).dst = (c (h.atLayer j)).src := by
  obtain ⟨hi,ei⟩ := h.at_spec i
  obtain ⟨hj,ej⟩ := h.at_spec j
  have hn : h.atLayer i ≠ h.atLayer j := by
    intro e
    rw [e,ej] at ei
    omega
  exact (h.1 _ hi _ hj hn).connected (by rw [ei,ej,he])

end Full
end SAP.Quantitative.Path
