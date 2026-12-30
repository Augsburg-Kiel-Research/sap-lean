/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGThird

@[expose] public section

/-! # A uniform bound for all third derivatives on an interior box -/

namespace SAP.Lower.Gaussian
open Set
noncomputable section

def directions (η : ℝ) :=
  Icc (line η) (line (1-η)) ×ˢ Icc (line (-1)) (line 1)

def derivatives (p : Quad × Quad) := ∑ i, ∑ j, ∑ k, |termD p.1 p.2 i j k|

theorem derivatives_cont : Continuous derivatives :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => (termD_cont i j k).abs

theorem termD_le (y w : Quad) (i j k : Idx) : |termD y w i j k| ≤ derivatives (y,w) := by
  unfold derivatives
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun l => |termD y w i j l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

theorem speed_cont {η : ℝ} (hη : 0 < η) :
    ContinuousOn (fun p : Quad × Quad => (scores p.1,speed p.1 p.2)) (directions η) := by
  have hs : ∀ i, ContinuousOn (fun p : Quad × Quad => scores p.1 i) (directions η) := by
    intro i p hp
    have hi : p.1 i ∈ Ioo (0:ℝ) 1 :=
      ⟨hη.trans_le (hp.1.1 i), lt_of_le_of_lt (hp.1.2 i) (by unfold line;linarith)⟩
    exact ((score_deriv hi).continuousAt.comp (f := fun q : Quad × Quad => q.1 i)
      ((continuous_apply i).comp continuous_fst).continuousAt).continuousWithinAt
  refine (continuousOn_pi.mpr hs).prodMk (continuousOn_pi.mpr fun i => ?_)
  exact ((continuous_apply i).comp continuous_snd).continuousOn.div
    (phi_cont.comp_continuousOn (hs i)) (fun p _ => (phi_pos _).ne')

theorem termD_bound {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x v : Quad, InBox η x → (∀ i, |v i| ≤ 1) →
      ∀ i j k, |termD (scores x) (speed x v) i j k| ≤ M := by
  have hc : IsCompact (directions η) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hc.bddAbove_image (derivatives_cont.comp_continuousOn (speed_cont hη))
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro x v hx hv i j k
  have hp : (x,v) ∈ directions η :=
    ⟨⟨fun i => (hx i).1,fun i => (hx i).2⟩,⟨fun i => (abs_le.mp (hv i)).1,
      fun i => (abs_le.mp (hv i)).2⟩⟩
  exact (termD_le _ _ _ _ _).trans ((hM ⟨(x,v),hp,rfl⟩).trans (le_max_left _ _))

end
end SAP.Lower.Gaussian
