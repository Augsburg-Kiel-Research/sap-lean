/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerRanks

@[expose] public section

/-!
# The local inequality inside a gap

The input consists of slot counts, remaining widths and the order restrictions
implied by the guards. The output supplies a set of designated rewards, their
rank-preserving injection into the gap and the local profit inequality.
-/

namespace SAP.Lower
open Finset

variable {α β : Type}

private theorem exchange [DecidableEq α] {s a : Finset α} {w : α → ℚ} {m δ : ℚ}
    (hs : ∀ x ∈ s, w x ≤ m) (ha : ∀ y ∈ a, y ∉ s → m+δ ≤ w y) :
    s.sum w + a.card*m + (a \ s).card*δ ≤ a.sum w + s.card*m := by
  have h₁ : (s \ a).sum w ≤ (s \ a).card*m := by
    simpa using sum_le_card_nsmul (s \ a) w m (fun x hx => hs x (mem_sdiff.mp hx).1)
  have h₂ : (a \ s).card*(m+δ) ≤ (a \ s).sum w := by
    have hu := sum_le_sum (s := a \ s) (f := fun _ => m+δ) (g := w)
      (fun x hx => ha x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
    simpa using hu
  have h₃ := sum_inter_add_sum_sdiff s a w
  have h₄ := sum_inter_add_sum_sdiff a s w
  rw [inter_comm a s] at h₄
  have h₅ : ((s \ a).card : ℚ) + (s ∩ a).card = s.card := by
    exact_mod_cast card_sdiff_add_card_inter s a
  have h₆ : ((a \ s).card : ℚ) + (s ∩ a).card = a.card := by
    rw [inter_comm s a]
    exact_mod_cast card_sdiff_add_card_inter a s
  linarith [congrArg (fun x : ℚ => x*m) h₅, congrArg (fun x : ℚ => x*m) h₆]

/-- At the initial slot two complete layers force exactly two copies of
the labels of the gap. This uses the extra width only once. -/
theorem initial_labels [DecidableEq α] {s g h : Finset α} {w : α → ℚ} {m δ ε : ℚ}
    (hs : ∀ x ∈ s, w x ≤ m) (hg : ∀ y ∈ g, y ∉ s → m+δ ≤ w y)
    (hh : ∀ y ∈ h, y ∉ s → m+δ ≤ w y)
    (hδ : 0 < δ) (hε : ε < δ)
    (hc : g.card+h.card = 2*s.card)
    (hw : g.sum w + h.sum w ≤ 2*s.sum w + ε) :
    g = s ∧ h = s := by
  have hc' : (g.card : ℚ)+h.card = 2*s.card := by exact_mod_cast hc
  have hbound : (((g \ s).card : ℚ) + (h \ s).card)*δ ≤ ε := by
    linarith [exchange hs hg, exchange hs hh, congrArg (fun x : ℚ => x*m) hc']
  have he : (g \ s).card + (h \ s).card < 1 := by
    by_contra! hne
    have hl : (1 : ℚ) ≤ ((g \ s).card : ℚ)+(h \ s).card := by exact_mod_cast hne
    linarith [mul_le_mul_of_nonneg_right hl hδ.le]
  have hg' : g ⊆ s := by
    intro x hx
    by_contra hx'
    have hpos := card_pos.mpr (show (g \ s).Nonempty from ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩)
    omega
  have hh' : h ⊆ s := by
    intro x hx
    by_contra hx'
    have hpos := card_pos.mpr (show (h \ s).Nonempty from ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩)
    omega
  have hg₁ := card_le_card hg'
  have hh₁ := card_le_card hh'
  exact ⟨eq_of_subset_of_card_le hg' (by omega), eq_of_subset_of_card_le hh' (by omega)⟩

/-- At the final rank slot, a missing replacement would force one extra
reward. Its height exceeds the available width even if all ranks drop. -/
theorem replacement_labels [DecidableEq α] {s a : Finset α} {z : Finset β}
    {w : α → ℚ} {rank : α → ℕ} {r : β → ℕ} {F ζ ε m γ : ℚ}
    (hs : ∀ x ∈ s, w x ≤ m) (ha : ∀ y ∈ a, y ∉ s → m ≤ w y)
    (hm : m ≤ 1) (hζ : 0 < ζ) (hε : 0 ≤ ε)
    (hr : ∀ i ∈ s, (rank i : ℚ)*ζ ≤ γ) (hF : 1 + s.card*γ + ε < F)
    (hcard : a.card ≤ s.card) (hc : a.card+z.card = 2*s.card)
    (hw : a.sum w + (∑ i ∈ z, (F+r i*ζ)) ≤ s.sum w + (∑ i ∈ s, (F+rank i*ζ)) + ε) :
    a.card = s.card ∧ z.card = s.card ∧ s.sum w ≤ a.sum w := by
  have ha' (y) (hy : y ∈ a) (hy' : y ∉ s) : m+0 ≤ w y := by simpa using ha y hy hy'
  have he : s.sum w + a.card*m ≤ a.sum w + s.card*m := by simpa using exchange hs ha'
  have hr' : (∑ i ∈ s, (F+rank i*ζ)) ≤ s.card*(F+γ) := by
    simpa using sum_le_card_nsmul s (fun i => (F+rank i*ζ)) (F+γ)
      (fun i hi => add_le_add_right (hr i hi) F)
  have hz : z.card*F ≤ (∑ i ∈ z, (F+r i*ζ)) := by
    have hu := sum_le_sum (s := z) (f := fun _ => F) (g := fun i => F+r i*ζ)
      (fun _ _ => le_add_of_nonneg_right (by positivity))
    simpa using hu
  have hγ : 0 ≤ (s.card : ℚ)*γ := by
    by_cases hn : s.Nonempty
    · obtain ⟨i,hi⟩ := hn
      exact mul_nonneg (by positivity) (le_trans (by positivity) (hr i hi))
    · rw [not_nonempty_iff_eq_empty.mp hn]; simp
  have heq : a.card = s.card := by
    by_contra hne
    have hd : (a.card : ℚ)+1 ≤ s.card := by
      exact_mod_cast show a.card+1 ≤ s.card by omega
    have hc' : (a.card : ℚ)+z.card = 2*s.card := by exact_mod_cast hc
    have hmul := mul_le_mul_of_nonneg_right hd (show 0 ≤ F-m by linarith)
    linarith [congrArg (fun x : ℚ => x*F) hc']
  rw [heq] at he
  exact ⟨heq, by omega, by linarith⟩

end SAP.Lower
