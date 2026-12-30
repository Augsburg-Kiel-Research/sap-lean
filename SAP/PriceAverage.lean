/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceWindows

@[expose] public section

/-! No independence of marks, omissions and threshold guesses is needed.
Each charge has a coordinate fixed before the choice of a residue. -/
namespace SAP.Quantitative.Price
open Finset Tiny
open scoped Classical
noncomputable section
variable {ι : Type} (P : Classes ι) (V : Plan)

def sampled (S : Finset ι) (A : ι → Finset ℕ) (r : ℕ) := S.filter fun i => r ∈ A i

theorem sample_sum (S : Finset ι) (A : ι → Finset ℕ) (m : ℕ)
    (h : ∀ i, A i ⊆ range V.L) (hc : ∀ i, (A i).card = m) :
    ∑ r ∈ range V.L, wt P (sampled S A r) = m * wt P S := by
  simp only [wt,Cutoff.share,Instance.value,Rat.cast_sum,div_eq_mul_inv,← sum_mul,← mul_sum,
    sampled,sum_filter,apply_ite Rat.cast,Rat.cast_zero]
  rw [sum_comm]
  have e (i : ι) : (range V.L).filter (fun r => r ∈ A i) = A i := by
    ext r
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hr => h _ hr
  simp only [← sum_filter,e,sum_const,hc,nsmul_eq_mul,← mul_sum]
  ring

variable [DecidableEq ι] (y : ι → ℝ) (D : ι → Bool) (a : Bool) (U : Finset ι)

def marks := sampled U (fun i => V.hits (clearance P.X y a i))
def ordinary := sampled ((graph P y D V.δ).neighbor a U) (fun i => V.expanded (P.X.height i))
def old := sampled (exceptional P y D) (fun i => V.expanded (P.X.height i))
def transition := sampled (exceptional P y D)
  (fun i => V.expanded (inward P.X y a i + P.X.height i))
def loss (r : ℕ) :=
  wt P (ordinary P V y D a U r) + wt P (old P V y D r) + wt P (transition P V y D a r)

omit [DecidableEq ι] in
theorem marks_sum : ∑ r ∈ range V.L, wt P (marks P V y a U r) = V.N * wt P U :=
  sample_sum P V _ _ _ (fun _ => V.sub _ _) (fun _ => V.count _ (by have := V.period; omega))

theorem loss_sum :
    ∑ r ∈ range V.L, loss P V y D a U r =
      (V.N+1:ℝ)*(wt P ((graph P y D V.δ).neighbor a U)+2*wt P (exceptional P y D)) := by
  have eq (W : Finset ι) (f : ι → ℝ) :
      ∑ r ∈ range V.L, wt P (sampled W (fun i => V.expanded (f i)) r) = (V.N+1:ℝ)*wt P W := by
    rw [← Nat.cast_add_one]
    exact sample_sum P V _ _ _ (fun _ => V.sub _ _) (fun _ => V.count _ V.period.le)
  unfold loss ordinary old transition
  rw [sum_add_distrib,sum_add_distrib,eq,eq,eq]
  ring

def error : ℝ := 6*(b/64) + 3/2^210
def offer (hp : 0 < P.X.value P.s) (r : ℕ) :=
  (P.mass hp).A + wt P (marks P V y a U r) - loss P V y D a U r - error

theorem prices (hp : 0 < P.X.value P.s) (hn : (P.mass hp).Near)
    {w : ℝ} (he : wt P (exceptional P y D) ≤ w)
    (h : ∀ a, ∀ U ⊆ (graph P y D V.δ).left a, ∀ r ∈ range V.L,
      offer P V y D a U hp r ≤ 2+b) :
    (graph P y D V.δ).Bound P (deficiency V.N V.L w) := by
  intro a U hu
  let R := (graph P y D V.δ).neighbor a U
  have ht : R ⊆ P.s := (filter_subset _ _).trans (((covers P y D V.δ).sub a).trans
    ((filter_subset _ _).trans (Position.sub_near P)))
  have lim : wt P R ≤ 3 := (mono P hp ht).trans (by
    exact le_of_eq (mul_div_cancel_right₀ _ (Rat.cast_ne_zero.mpr hp.ne')))
  have f := sum_le_sum (h a U hu)
  simp only [offer,sum_sub_distrib,sum_add_distrib,marks_sum,loss_sum,sum_const,card_range,
    nsmul_eq_mul] at f
  have nn : (0:ℝ) < V.N := by exact_mod_cast (show 0 < V.N by have := V.nmin; omega)
  have g : (V.N:ℝ)*wt P U ≤ V.N*wt P R + 3 + (3*b+error)*V.L + 2*(V.N+1:ℝ)*w := by
    unfold R at lim ⊢
    linarith only [f,lim,mul_le_mul_of_nonneg_left hn.a_low (Nat.cast_nonneg V.L),
      mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (V.N+1:ℝ))]
  apply (mul_le_mul_iff_right₀ nn).mp
  apply g.trans
  change _ ≤ (V.N:ℝ)*(wt P R+_)
  unfold deficiency error
  field_simp
  exact le_of_eq (by ring)

end
end SAP.Quantitative.Price
