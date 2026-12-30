/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGOrthant

@[expose] public section

/-! # Symmetry of the triple densities -/

namespace SAP.Lower.Gaussian
noncomputable section

def tri (n : ℕ) (S : Axes) (x : Quad) (r : ℝ) (i j k : Idx) :=
  φ (x i)/sigma r ^ 2 * two (C (n-1)) (S.erase i) (cond i x r) (step r) j k

theorem tri_eq (n : ℕ) (S : Axes) (x : Quad) (r : ℝ) (i j k : Idx) :
    tri n S x r i j k =
    pair i j x r * factor r * φ (cond₂ i j x r k) *
    C (n-1) (((S.erase i).erase j).erase k) (cond k (cond₂ i j x r) (step (step r)))
      (step (step (step r))) := by
  unfold tri two pair cond₂ factor
  ring

theorem tri_ij (n : ℕ) (S : Axes) (x : Quad) {r : ℝ} (hr : Safe 2 r) (i j k : Idx) :
    tri n S x r i j k = tri n S x r j i k := by
  rw [tri_eq,tri_eq,pair_swap i j x hr,cond₂_swap i j x hr,erase_swap S i j]

theorem tri_jk (n : ℕ) (S : Axes) (x : Quad) {r : ℝ} (hr : Safe 2 (step r)) (i j k : Idx) :
    tri n S x r i j k = tri n S x r i k j := by
  rw [tri,tri,two_swap _ _ _ hr]

theorem cond_prod {f : Quad → ℝ → ℝ} (hf : Continuous (fun p : Quad × ℝ => f p.1 p.2))
    (i : Idx) : Continuous (fun p : Quad × ℝ =>
      φ (p.1 i)/sigma p.2 ^ 2 * f (cond i p.1 p.2) (step p.2)) :=
  ((phi_cont.comp ((continuous_apply i).comp continuous_fst)).div
    ((sigma_cont.comp continuous_snd).pow 2) (fun p => (pow_pos (sigma_pos p.2) 2).ne')).mul
    (hf.comp ((cond_cont i).prodMk (step_cont.comp continuous_snd)))

theorem tri_cont (n : ℕ) (S : Axes) (i j k : Idx) :
    Continuous (fun p : Quad × ℝ => tri n S p.1 p.2 i j k) :=
  cond_prod (f := fun x r => two (C (n-1)) (S.erase i) x r j k)
    (two_cont (C_cont (n-1)) (S.erase i) j k) i

def triples (S : Axes) (f : Idx → Idx → Idx → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, f i j k

theorem triples_ij (S : Axes) (f : Idx → Idx → Idx → ℝ) :
    triples S f = triples S (fun i j k => f j i k) := by
  unfold triples
  rw [show (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, f i j k) =
    pairs S (fun i j => ∑ k ∈ (S.erase i).erase j, f i j k) from rfl, pairs_swap]
  unfold pairs
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [erase_swap]

theorem triples_jk (S : Axes) (f : Idx → Idx → Idx → ℝ) :
    triples S f = triples S (fun i j k => f i k j) :=
  Finset.sum_congr rfl fun i _ => pairs_swap (S.erase i) (f i)

theorem triples_v₂ (n : ℕ) (S : Axes) (x v : Quad) {r : ℝ} (hr : Safe 2 r) :
    triples S (fun i j k => v j * tri n S x r i j k) =
    triples S (fun i j k => v i * tri n S x r i j k) := by
  rw [triples_ij]
  exact congrArg (triples S) (funext fun i => funext fun j => funext fun k =>
    congrArg (v i * ·) (tri_ij _ _ _ hr j i k))

theorem triples_v₃ {n : ℕ} {S : Axes} (hs : S.card = n+2) (x v : Quad) {r : ℝ}
    (hr : Safe (n+2) r) :
    triples S (fun i j k => v k * tri n S x r i j k) =
    triples S (fun i j k => v i * tri n S x r i j k) := by
  rw [← triples_v₂ n S x v (hr.two (by omega)),triples_jk]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun k hk => ?_
  have he := Finset.card_pos.mpr ⟨k,hk⟩
  rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi,hs] at he
  exact congrArg (v j * ·) (tri_jk n S x (hr.next.two (by omega)) i k j)

end
end SAP.Lower.Gaussian
