/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTaylor

@[expose] public section

/-! # Clipping to an interior box and passing to the supporting line -/

namespace SAP.Lower
open Finset Cube Sampler
noncomputable section

def line (d x : ℝ) : ℝ := q₀ + 4*(1-d)*(x-t)

def clip (η x : ℝ) : ℝ := η+(1-2*η)*x

theorem clip_bounds {η x : ℝ} (hη : 0 < η) (hu : η < 1/2) (hl : 0 ≤ x) (hx : x ≤ 1) :
    η ≤ clip η x ∧ clip η x ≤ 1-η ∧ x-η ≤ clip η x ∧ clip η x ≤ x+η := by
  unfold clip
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem clip_product {η : ℝ} (hη : 0 < η) (hu : η < 1/2)
    (x : Quad) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (S : Finset (Fin 4)) :
    (∏ i ∈ S, clip η (x i)) ≤ (∏ i ∈ S, x i) + S.card * η := by
  have hb := fun i => clip_bounds hη hu (hx i).1 (hx i).2
  have hp : ∀ T : Finset (Fin 4), (∏ i ∈ T, x i) ≤ 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      rw [prod_insert hj]
      exact (mul_le_of_le_one_right (hx j).1 ih).trans (hx j).2
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [prod_insert hj,prod_insert hj,card_insert_of_notMem hj,Nat.cast_succ]
    have hn : 0 ≤ ∏ i ∈ S, x i := prod_nonneg fun i _ => (hx i).1
    have hh := hb j
    have hc : 0 ≤ clip η (x j) := by linarith [hh.1]
    linarith [mul_le_mul_of_nonneg_left ih hc,
      mul_le_mul_of_nonneg_right hh.2.2.2 hn,
      mul_le_mul_of_nonneg_right hh.2.1 (show 0 ≤ S.card*η by positivity),
      mul_le_mul_of_nonneg_right (hp S) hη.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (sq_nonneg η)]

/-- Only the supporting line, product bound and interior Taylor estimates
are needed from the Gaussian distribution function. -/
structure Interior (J : Quad → ℝ) (d : ℝ) : Prop where
  lower : 0 ≤ d
  upper : d ≤ slope
  diagonal : ∀ s, 0 ≤ s → s ≤ 1 → line d s ≤ J (fun _ => s)
  product : ∀ x, InBox 0 x → J x ≤ ∏ j, x j
  taylor : ∀ η : ℝ, 0 < η → η < 1/2 → ∃ C, 0 ≤ C ∧ Taylor J η C

variable {J : Quad → ℝ} {d η : ℝ}

theorem Interior.bridge (A : Interior J d) (hη : 0 < η) (hu : η < 1/2)
    {C : ℝ} (hC : 0 ≤ C) (ht : Taylor J η C) :
    Bridge (line d) (fun x => J (fun i => clip η (x i))) (8*C) η where
  diag s hs hs' := by
    obtain ⟨hl,hr,he,_⟩ := clip_bounds hη hu hs hs'
    have h := A.diagonal (clip η s) (by linarith) (by linarith)
    have hd : d ≤ 1 := A.upper.trans (by norm_num [slope])
    unfold line at h ⊢
    linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hd),mul_nonneg hη.le A.lower]
  prod x hx := by
    have hb := fun i => clip_bounds hη hu (hx i).1 (hx i).2
    refine le_trans (A.product _ (fun j => ⟨hη.le.trans (hb j).1,
      (hb j).2.1.trans (by linarith)⟩)) ?_
    simpa using clip_product hη hu x hx univ
  localStep x v hx hv := by
    let y := fun j => clip η (x j)
    let w := fun j => (1-2*η)*v j
    have he : ∀ a i, y i + shift w a i = clip η (x i + chi (atomBit a i)*v i) := by
      intros;unfold y w shift shock clip;ring
    have hy : InBox η y := fun j => by
      have hh := clip_bounds hη hu (hx j).1 (hx j).2
      exact ⟨hh.1,hh.2.1⟩
    have hw : ∀ a, InBox η (fun i => y i + shift w a i) := by
      intro a i
      simp only [he]
      have hh := clip_bounds hη hu (hv i (atomBit a i)).1 (hv i (atomBit a i)).2
      exact ⟨hh.1,hh.2.1⟩
    have hh := ht.step hC y w hy hw
    simp only [he] at hh
    refine hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
    refine sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) ?_ _
    unfold w
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem Interior.four (A : Interior J d) :
    ∀ η : ℝ, 0 < η → η < 1/2 → ∃ C, 0 ≤ C ∧ FourCompare (line d) C η := by
  intro ε hε hu
  obtain ⟨C,hC,ht⟩ := A.taylor ε hε hu
  exact ⟨8*(8*C),by positivity,four_compare (A.bridge hε hu hC ht) (by positivity)⟩

theorem Interior.supporting (A : Interior J d) : Game.Diagonal (line d) d := by
  refine ⟨by simp [line],A.lower,A.upper,?_⟩
  intro s _ _
  simp [line]

theorem Interior.gap (A : Interior J d) {ρ : ℚ} (hρ : 1 ≤ ρ) (hr : ρ < 1107412/1100819) :
    Game.Gap ρ :=
  Game.game_gap_below hρ hr A.supporting A.four

theorem Interior.gap_168 (A : Interior J d) : Game.Gap (168/167) :=
  Game.game_gap_168 A.supporting A.four

end
end SAP.Lower
