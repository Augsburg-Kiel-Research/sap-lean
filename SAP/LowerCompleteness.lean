/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerRewards

@[expose] public section

/-!
# From a family of blocked runs to a Yes packing

We keep every guard, the dividers outside the runs, all selectors and
at least `n-(D+P-1)` triples. Moving the later triples into the preceding
run does not change the profit of any selected job.
-/

namespace SAP.Lower.Gadget
open Finset
variable {n m P n₀ : ℕ} {ξ ρ : ℚ} {G : Gadget n m P}

namespace Runs
variable (R : G.Runs) (win : Fin n → Fin m × Fin 3)

theorem triple_included {i : Fin n} (hi : i ∈ R.kept) :
    Job.g i ∈ (R.core win).jobs ∧ Job.h i ∈ (R.core win).jobs ∧ Job.a i ∈ (R.core win).jobs := by
  rcases R.kept_origin hi with hf|⟨k,hl,hr⟩
  · exact ⟨R.issue win (Visit.cell hf .g),R.issue win (Visit.cell hf .h),
      R.issue win (Visit.cell hf .a)⟩
  · exact ⟨R.issue win (Visit.run (k := k) (.g i hl hr)),
      R.issue win (Visit.run (k := k) (.h i hl hr)),
      R.issue win (Visit.run (k := k) (.a i hl hr))⟩

theorem selectors_included :
    (picks (R.core win).jobs .early).card = P ∧ (picks (R.core win).jobs .late).card = P := by
  have he : picks (R.core win).jobs .early = univ := eq_univ_of_forall fun k =>
    mem_pick.mpr (R.issue win (Visit.run (k := k) .early))
  have hl : picks (R.core win).jobs .late = univ := eq_univ_of_forall fun k =>
    mem_pick.mpr (R.issue win (Visit.run (k := k) .late))
  simp [he,hl]

theorem selected_profit (hw : reward G.cellRank R.opened ≤ (rewards (R.core win).jobs).card) :
    b*n-P*((G.D : ℚ)-1)-3*((G.D : ℚ)+P-1)+P*G.D-2*P+reward G.cellRank R.opened ≤
      G.raw.value ((R.core win).jobs ∪ support m P R.bars) := by
  let C := R.core win
  have hg : R.kept ⊆ picks C.jobs .g := fun _ h => mem_pick.mpr (R.triple_included win h).1
  have hh : R.kept ⊆ picks C.jobs .h := fun _ h => mem_pick.mpr (R.triple_included win h).2.1
  have ha : R.kept ⊆ picks C.jobs .a := fun _ h => mem_pick.mpr (R.triple_included win h).2.2
  have hk : (n : ℚ) ≤ R.kept.card+(((G.D-1 : ℕ) : ℚ))+P := by exact_mod_cast R.kept_count
  have hb : ((n-1 : ℕ) : ℚ) ≤ R.bars.card+P*((G.D-1 : ℕ) : ℚ) := by exact_mod_cast R.bars_count
  have hd : 1 ≤ G.D := le_trans (by decide : 1 ≤ 4) G.large
  rw [Nat.cast_sub hd,Nat.cast_one] at hk hb
  rw [Nat.cast_sub G.positive,Nat.cast_one] at hb
  rw [Core.value,G.sum_profit (R.core win).elig,labels_card,labels_card,labels_card,
    (R.selectors_included win).1,(R.selectors_included win).2]
  unfold b
  have h₁ := Nat.cast_le (α := ℚ) |>.mpr (card_le_card hg)
  have h₂ := Nat.cast_le (α := ℚ) |>.mpr (card_le_card hh)
  have h₃ := Nat.cast_le (α := ℚ) |>.mpr (card_le_card ha)
  have h₄ := Nat.cast_le (α := ℚ) |>.mpr hw
  unfold C at h₁ h₂ h₃
  linarith [congrArg (fun x : ℚ => slope*x) G.pd]

theorem packing (hw : (t-ξ)*n ≤ (reward G.cellRank R.opened : ℚ)) :
    YesLayout G.scaled n G.D P ξ profitScale := by
  obtain ⟨win,he⟩ := R.winners
  let C := R.core win
  refine ⟨C.jobs ∪ support m P R.bars,reward G.cellRank R.opened,
    (G.scaled_feasible _).mpr C.feasible,hw,?_⟩
  rw [G.scaled_value,mul_comm (profitScale : ℚ)]
  exact mul_le_mul_of_nonneg_right (R.selected_profit win he) (by positivity)

theorem completeness (h : Replication n₀ n G.D P ξ)
    (hw : (t-ξ)*n ≤ (reward G.cellRank R.opened : ℚ)) :
    ∃ s, G.scaled.Feasible s ∧ (b+t-2*ξ)*n*profitScale ≤ G.scaled.value s :=
  yes_profit h (by norm_num [profitScale]) (R.packing hw)

end Runs

/-- The gap test on the actual constructed instance. The Yes promise
uses only a set of ordered runs and their reward. The No promise is
the averaged test bound on the ordered batches. -/
theorem separates_layouts {γ : Type} [DecidableEq γ] {batch : ℕ → γ}
    {s : Finset (Job n m P)} {y : Job n m P → ℚ}
    (h : Replication n₀ n G.D P ξ) (hρ : 1 ≤ ρ) (hs : Separates ρ ξ)
    (hc : Consecutive batch id)
    (hm : ∀ w, ((Icc 1 n).filter (fun i => batch i = w)).card ≤ n₀)
    (ha : G.scaled.Approx ρ s y) :
    ((∃ R : G.Runs, (t-ξ)*n ≤ (reward G.cellRank R.opened : ℚ)) →
      (b+f+2*ξ)*n*profitScale < G.scaled.value s) ∧
    (NoPromise (Icc 1 n) batch G.cellRank ξ →
      G.scaled.value s ≤ (b+f+2*ξ)*n*profitScale) := by
  constructor
  · rintro ⟨R,hw⟩
    obtain ⟨a,hfeas,hv⟩ := R.completeness h hw
    have hu := hv.trans (ha.2 _ hfeas)
    have hl := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hs.2.2 h.total_pos)
      (show (0 : ℚ) < profitScale by norm_num [profitScale])
    by_contra! hle
    linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ ρ by linarith)]
  · exact fun hno => G.soundness h hs.1.le hc hm hno ⟨_,ha.1⟩

end SAP.Lower.Gadget
