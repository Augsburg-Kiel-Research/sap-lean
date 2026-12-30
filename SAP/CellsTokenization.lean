/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsComparison
public import SAP.CellsScale
public import SAP.CellsTrace

@[expose] public section

/-!
# Translating the demand constraints into token tests

It suffices to test each cell at the start of each task. This also
works for rational time endpoints and repeated starts. Arc availability
is a separate test, since even a single task of tiny height uses the
cell throughout its lifetime.
-/

namespace SAP.Cells
open Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (I : Instance ι) (w : κ → ℚ) (L : ℚ) (f : ι → Option κ)

def requests (c : κ) (t : ℚ) : Finset ι :=
  univ.filter fun i => f i = some c ∧ I.Active i t

def tests (k : κ × ι) : Finset ι := requests I f k.1 (I.start k.2)

def scale (i : ι) : ℚ := (f i).elim 0 fun c => L * I.height i / w c

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem scale_nonneg (hw : ∀ c, 0 < w c) (hL : 0 ≤ L) (i : ι) :
    0 ≤ scale I w L f i := by
  unfold scale
  cases f i with
  | none => exact le_rfl
  | some c => exact div_nonneg (mul_nonneg hL (I.pos i).le) (hw c).le

omit [DecidableEq ι] in
theorem mem_requests {i : ι} {c : κ} {t : ℚ} :
    i ∈ requests I f c t ↔ f i = some c ∧ I.Active i t := by simp [requests]

omit [DecidableEq ι] in
theorem amount_eq (c : κ) (t : ℚ) :
    Choices.load (demand I t) (some c) f = ∑ i ∈ requests I f c t, I.height i := by
  rw [requests,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : f i = some c <;> simp [Choices.contribution,demand,h]

omit [DecidableEq ι] in
theorem normalized (c : κ) (t : ℚ) :
    ∑ i ∈ requests I f c t, scale I w L f i =
      L * Choices.load (demand I t) (some c) f / w c := by
  rw [amount_eq,mul_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [scale,((mem_requests I f).mp hi).1,← div_eq_mul_inv]
  rfl

variable {L} {η : ℚ}

omit [DecidableEq ι] in
theorem test_mass (hw : ∀ c, 0 < w c) (hL : 0 ≤ L)
    (hl : ∀ c t, Choices.load (demand I t) (some c) f ≤ (1-6*η)*w c) (k : κ × ι) :
    ∑ i ∈ tests I f k, scale I w L f i ≤ (1-6*η)*L := by
  rw [tests,normalized,div_le_iff₀ (hw _)]
  exact (mul_le_mul_of_nonneg_left (hl _ _) hL).trans_eq (by ring)

omit [DecidableEq ι] in
theorem all_slots (hw : ∀ c, 0 < w c) (hη : η ≤ 1/32) (hL : 0 < L)
    (hs : ∀ k, ∑ i ∈ tests I f k, scale I w L f i ≤ (1-2*η)*L)
    (c : κ) (t : ℚ) :
    Choices.load (demand I t) (some c) f ≤ budget η (w c) := by
  by_cases hn : (requests I f c t).Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image _ I.start hn
    have hsub : requests I f c t ⊆ requests I f c (I.start j) := by
      intro i hi
      obtain ⟨hc,ha⟩ := (mem_requests I f).mp hi
      exact (mem_requests I f).mpr ⟨hc,hmax i hi,((mem_requests I f).mp hj).2.1.trans_lt ha.2⟩
    have he := hs (c,j)
    rw [tests,normalized,div_le_iff₀ (hw _)] at he
    have hb : Choices.load (demand I (I.start j)) (some c) f ≤ budget η (w c) := by
      apply (mul_le_mul_iff_right₀ hL).mp
      exact he.trans_eq (by dsimp only [budget]; ring)
    apply le_trans _ hb
    rw [amount_eq,amount_eq]
    exact sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (I.pos i).le
  · rw [amount_eq,not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact budget_nonneg hη (hw c).le

variable [Fintype κ]
    {I w f} {x : ι → κ → ℚ} {lo : κ → ℚ}

theorem Fractional.packed_result (A : Fractional I w η x)
    (hη : 0 < η) (h1 : η ≤ 1/32) (hL : 0 < L)
    (hlo : ∀ c, 0 ≤ lo c) (htop : ∀ c, lo c + w c ≤ I.capacity)
    (hsep : ∀ c d, c ≠ d → lo c + w c ≤ lo d ∨ lo d + w d ≤ lo c)
    (hf : ∀ i c, f i = some c → 0 < x i c)
    (hs : ∀ k, ∑ i ∈ tests I f k, scale I w L f i ≤ (1-2*η)*L) :
    I.Fits (assigned f) (fun i => (addresses I η lo w (members f) f i : ℝ)) := by
  have g := A.ready hlo htop hsep hf (all_slots I w f A.positive h1 hL hs)
  exact g.fits hη h1 (fun i hi => (assigned_iff f i).mp hi)

end SAP.Cells
