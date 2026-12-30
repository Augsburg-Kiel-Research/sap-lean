/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadColor

@[expose] public section

/-!
# An additive bound for covered intervals

The sum of clipped lengths is monotone. On any fully covered
interval it increases by at least the length of the interval.
This substitutes a finite rational calculation for union measure.
-/
namespace SAP.Quantitative.Trim.Broad
open Finset
variable {ι : Type} (s : Finset ι) (L R : ι → ℚ)

def clip (a b t : ℚ) := min b (max a t)
def potential (t : ℚ) := ∑ i ∈ s, clip (L i) (R i) t

theorem clip_mono (a b : ℚ) : Monotone (clip a b) := fun _ _ h =>
  min_le_min le_rfl (max_le_max le_rfl h)

theorem monotone : Monotone (potential s L R) := fun _ _ h =>
  sum_le_sum fun _ _ => clip_mono _ _ h

theorem potential_upper (h : ∀ i ∈ s, L i ≤ R i) (a b : ℚ) :
    potential s L R b - potential s L R a ≤ ∑ i ∈ s, (R i - L i) := by
  rw [potential,potential,← sum_sub_distrib]
  exact sum_le_sum fun _ hi => sub_le_sub (min_le_left _ _)
    (le_min (h _ hi) (le_max_left _ _))

variable {s L R} {a b : ℚ}

theorem potential_lower (h : ∀ z, a ≤ z → z < b → ∃ i ∈ s, L i ≤ z ∧ z < R i)
    (hab : a ≤ b) : b-a ≤ potential s L R b - potential s L R a := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases hab.eq_or_lt with rfl|hab
    · simp
    obtain ⟨i,hi,hl,hr⟩ := h a le_rfl hab
    let c := min b (R i)
    have h₁ : a ≤ c := le_min hab.le hr.le
    have h₂ : c ≤ R i := min_le_right _ _
    have h₃ : c ≤ b := min_le_left _ _
    have hg : c-a ≤ potential s L R c - potential s L R a := by
      rw [potential,potential,← sum_sub_distrib,← add_sum_erase _ _ hi,
        clip,clip,max_eq_right (hl.trans h₁),max_eq_right hl,min_eq_right h₂,min_eq_right hr.le]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sub_nonneg.mpr (clip_mono _ _ h₁))
    have hh : ∀ z, c ≤ z → z < b → ∃ j ∈ s.erase i, L j ≤ z ∧ z < R j := by
      intro z hz hb
      obtain ⟨j,hj,h'⟩ := h z (h₁.trans hz) hb
      have he : R i ≤ z := (min_le_iff.mp hz).resolve_left hb.not_ge
      exact ⟨j,mem_erase.mpr ⟨fun eq => h'.2.not_ge (eq.symm ▸ he),hj⟩,h'⟩
    have hx := ih _ (erase_ssubset hi) hh h₃
    have hy : potential (s.erase i) L R b - potential (s.erase i) L R c ≤
        potential s L R b - potential s L R c := by
      simp only [potential,← sum_sub_distrib]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
        sub_nonneg.mpr (clip_mono _ _ h₃)
    linarith only [hx,hy,hg]

end SAP.Quantitative.Trim.Broad
