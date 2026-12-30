/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGHessian

@[expose] public section

/-! # Directional derivatives of the Hessian entries -/

namespace SAP.Lower.Gaussian
noncomputable section

def weightD (y w : Quad) (i : Idx) := (-y i * φ (y i)) * w i

def term (y : Quad) (i j k : Idx) :=
  two (C 2) Finset.univ y (1/6) i j / (φ (y i)*φ (y k))

def termD (y w : Quad) (i j k : Idx) :=
  (cartesianPair 2 Finset.univ y w (1/6) i j * (φ (y i)*φ (y k)) -
    two (C 2) Finset.univ y (1/6) i j *
      (weightD y w i * φ (y k) + φ (y i)*weightD y w k)) / (φ (y i)*φ (y k))^2

theorem term_deriv {y w : ℝ → Quad} {s : ℝ} (p : Path y w s) (i j k : Idx) (h : i ≠ j) :
    HasDerivAt (fun t => term (y t) i j k) (termD (y s) (w s) i j k) s := by
  have hd : ∀ l, HasDerivAt (fun t => φ (y t l)) (weightD (y s) (w s) l) s :=
    fun l => (phi_deriv _).comp s (p.atPoint l)
  have he := derivative_two (rule 2) universe_card p safe_four i (Finset.mem_univ _)
    j (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩)
  exact he.fun_div ((hd i).fun_mul (hd k)) (mul_pos (phi_pos _) (phi_pos _)).ne'

theorem entry_deriv (x v : Quad) (s : ℝ) (hi : inside (along x v s)) (i j k : Idx) (h : i ≠ j) :
    HasDerivAt (fun t => entry (along x v t) i j k)
      (termD (scores (along x v s)) (speed (along x v s) v) i j k) s := by
  obtain ⟨y,w,hp,hy,hw⟩ := score_path x v s hi
  refine HasDerivAt.congr_of_eventuallyEq ((term_deriv hp i j k h).congr_deriv ?_) ?_
  · rw [hy.eq_of_nhds,hw]
  · filter_upwards [hy] with t ht
    rw [ht]
    rfl

theorem insert_const {f : Quad → ℝ → ℝ} (hf : Continuous (fun p : Quad × ℝ => f p.1 p.2)) :
    Continuous (fun p : Quad × Quad => f p.1 (1/6)) :=
  hf.comp (continuous_fst.prodMk continuous_const)

theorem mass_cont (i j : Idx) :
    Continuous (fun p : Quad × Quad => two (C 2) Finset.univ p.1 (1/6) i j) :=
  insert_const (f := fun y r => two (C 2) Finset.univ y r i j)
    (two_cont (C_cont 2) _ i j)

theorem W_cont (i j : Idx) :
    Continuous (fun p : Quad × Quad => W 2 Finset.univ p.1 p.2 (1/6) i j) :=
  ((((continuous_apply i).comp continuous_snd).mul (((continuous_apply i).comp continuous_fst).add
    (continuous_const.mul ((continuous_apply j).comp continuous_fst)))).div_const _).mul
    (mass_cont i j)

theorem cartesian_cont (i j : Idx) :
    Continuous (fun p : Quad × Quad => cartesianPair 2 Finset.univ p.1 p.2 (1/6) i j) := by
  have ht (k : Idx) : Continuous (fun p : Quad × Quad => tri 2 Finset.univ p.1 (1/6) i j k) :=
    insert_const (f := fun y r => tri 2 Finset.univ y r i j k) (tri_cont 2 _ i j k)
  exact ((W_cont i j).add (W_cont j i)).neg.add
    (continuous_finsetSum ((Finset.univ.erase i).erase j) fun k _ =>
      (((continuous_apply k).comp continuous_snd).add (continuous_const.mul
        (((continuous_apply i).comp continuous_snd).add ((continuous_apply j).comp continuous_snd)))).mul
          (ht k))

theorem termD_cont (i j k : Idx) :
    Continuous (fun p : Quad × Quad => termD p.1 p.2 i j k) := by
  have h (l : Idx) : Continuous (fun p : Quad × Quad => φ (p.1 l)) :=
    phi_cont.comp ((continuous_apply l).comp continuous_fst)
  have hd (l : Idx) : Continuous (fun p : Quad × Quad => weightD p.1 p.2 l) :=
    ((((continuous_apply l).comp continuous_fst).neg.mul (h l))).mul
      ((continuous_apply l).comp continuous_snd)
  exact (((cartesian_cont i j).mul ((h i).mul (h k))).sub ((mass_cont i j).mul
    (((hd i).mul (h k)).add ((h i).mul (hd k))))).div (((h i).mul (h k)).pow 2)
      (fun p => (pow_pos (mul_pos (phi_pos _) (phi_pos _)) 2).ne')

end
end SAP.Lower.Gaussian
