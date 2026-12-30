/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerHypercontractive

@[expose] public section

/-! # Conditional means along a chain of revealed coordinates -/

namespace SAP.Lower.Cube
open Function Finset
noncomputable section

variable {L : Type} [Fintype L] [DecidableEq L]

def truncate (f : Cube L → ℝ) (S : Finset L) (a : Cube L) :=
  if support a ⊆ S then coeff f a else 0

def project (f : Cube L → ℝ) (S : Finset L) := poly (truncate f S)
def diff (f : Cube L → ℝ) (S : Finset L) (i : L) :=
  poly (part i true (truncate f (insert i S)))

theorem project_univ (f : Cube L → ℝ) : project f univ = f := by
  have he : truncate f univ = coeff f := by ext a; simp [truncate]
  rw [project,he,poly_coeff]

theorem project_empty (f : Cube L → ℝ) (y : Cube L) : project f ∅ y = mean f := by
  let z : Cube L := fun _ => false
  have hz : ∀ a : Cube L, support a ⊆ ∅ → a = z := by
    intro a ha
    ext i
    exact Bool.eq_false_iff.mpr fun h => notMem_empty i (ha (by simp [support,h]))
  unfold project poly
  rw [sum_eq_single z,mean_expect]
  · simp [truncate,z,support,coeff,expect,character,basis]
  · intro a _ ha
    simp [truncate,mt (hz a) ha]
  · simp

theorem truncate_part (f : Cube L → ℝ) {S : Finset L} {i : L} (hi : i ∉ S) :
    part i false (truncate f (insert i S)) = truncate f S := by
  ext a
  by_cases ha : a i = false
  · have he : support a ⊆ insert i S ↔ support a ⊆ S := by
      exact ⟨fun h j hj => (mem_insert.mp (h hj)).resolve_left
        (by rintro rfl; simp [support,ha] at hj), fun h => h.trans (subset_insert _ _)⟩
    simp [part,ha,show update a i false = a by rw [←ha,update_eq_self],truncate,he]
  · have hn : ¬ support a ⊆ S := fun h => hi (h (by simp [support,Bool.eq_true_of_not_eq_false ha]))
    simp [part,truncate,ha,hn]

theorem project_step (f : Cube L → ℝ) {S : Finset L} {i : L} (hi : i ∉ S)
    (b : Bool) (y : Cube L) :
    project f (insert i S) (update y i b) = project f S y + chi b * diff f S i y := by
  unfold project diff
  rw [poly_split,truncate_part f hi]

theorem project_bounds {f : Cube L → ℝ} {a b : ℝ} (hf : ∀ y, a ≤ f y ∧ f y ≤ b)
    (S : Finset L) (y : Cube L) : a ≤ project f S y ∧ project f S y ≤ b := by
  by_cases hs : S = univ
  · rw [hs,project_univ]; exact hf y
  · obtain ⟨i,_,hi⟩ := exists_of_ssubset (show S ⊂ (univ : Finset L) from
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hs⟩)
    have ht := project_bounds hf (insert i S) (update y i true)
    have hl := project_bounds hf (insert i S) (update y i false)
    rw [project_step f hi] at ht hl
    have hc : 2*chi true + 5*chi false = 0 := by norm_num [chi];ring
    constructor <;> linarith [congrArg (fun x => x * diff f S i y) hc]

termination_by Fintype.card L - S.card
decreasing_by
  all_goals
    have hc := card_le_univ (insert i S)
    rw [card_insert_of_notMem hi] at hc ⊢
    omega

theorem diff_bound {f : Cube L → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    {S : Finset L} {i : L} (hi : i ∉ S) (y : Cube L) : |diff f S i y| ≤ 1 := by
  have ht := project_bounds hf (insert i S) (update y i true)
  have hl := project_bounds hf (insert i S) (update y i false)
  rw [project_step f hi] at ht hl
  have hc : 1 ≤ chi true - chi false := by
    norm_num [chi]
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hc)
    (by rw [←abs_of_nonneg (show 0 ≤ chi true - chi false by linarith),←abs_mul,abs_le]
        constructor <;> linarith)

end
end SAP.Lower.Cube
