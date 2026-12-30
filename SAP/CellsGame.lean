/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPolicy

@[expose] public section

/-!
# Comparing the optimal game value with a prescribed assignment

A fixed comparison may stop early. We expose its random tape in
advance, charging only coordinates actually queried along the path.
Freshness of each queried coordinate is part of the inductive rule
for a coin toss. The losing events need not be independent.
-/

namespace SAP.Cells
open Finset Coin

variable {ι β α : Type} [Fintype ι] [DecidableEq ι]

theorem Choices.split (D : Choices ι Bool) (i : ι) (u d : (ι → Bool) → ℚ) :
    D.avg (fun f => if f i then u f else d f) =
    D.p i true * (D.pin i true).avg u + D.p i false * (D.pin i false).avg d := by
  rw [← D.restrict_avg,← D.restrict_avg]
  unfold Choices.avg
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  cases h : f i <;> simp [h]

namespace Game

inductive Replay (zs : ι → ℚ) : Finset ι → Game β α → ((ι → Bool) → ℚ) → Prop where
  | leaf {S x v} : Replay zs S (.leaf x v) (fun _ => v)
  | left {S l g r} (h : Replay zs S l g) : Replay zs S (.choose l r) g
  | right {S r g l} (h : Replay zs S r g) : Replay zs S (.choose l r) g
  | deterministic {S u d s g} (h : Replay zs S d g) :
      Replay zs S (.toss 0 s u d) g
  | toss {S i s u d g h} (hi : i ∈ S)
      (hu : Replay zs (S.erase i) u g) (hd : Replay zs (S.erase i) d h) :
      Replay zs S (.toss (zs i) s u d) (fun f => if f i then g f else h f)

variable {zs : ι → ℚ} {S : Finset ι} {g : Game β α} {score : (ι → Bool) → ℚ}

theorem Replay.dominates (play : Replay zs S g score) (D : Choices ι Bool)
    (hd : ∀ i ∈ S, ∀ b, D.p i b = prob (zs i) b) :
    D.avg score ≤ g.value := by
  induction play generalizing D with
  | leaf => exact (D.avg_const _).le
  | left _ ih => exact (ih D hd).trans (le_max_left _ _)
  | right _ ih => exact (ih D hd).trans (le_max_right _ _)
  | deterministic _ ih =>
    simpa [value,prob,frac] using ih D hd
  | @toss S i s u d v w hi _ _ iu id =>
    have hpin (b : Bool) (j : ι) (hj : j ∈ S.erase i) (a : Bool) :
        (D.pin i b).p j a = prob (zs j) a := by
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      rw [D.pin_other hne,hd j hj']
    rw [D.split,value,← hd i hi,← hd i hi]
    exact add_le_add (mul_le_mul_of_nonneg_left (iu _ (hpin true)) (D.nonneg _ _))
      (mul_le_mul_of_nonneg_left (id _ (hpin false)) (D.nonneg _ _))

variable [Fintype β] {η L U R W : ℚ} {active : β → Finset ι}

/-- The excess in the endpoint counter is paid once per cell and
slot, even if the comparison stops partway through that slot. -/
theorem Replay.lower (play : Replay zs univ g score)
    (hη : 0 < η) (h1 : η ≤ 1/32) (hL : 0 ≤ L) (hu : 0 ≤ U)
    (hz : ∀ i, 0 ≤ zs i) (hs : ∀ k, ∑ i ∈ active k, zs i ≤ (1-6*η)*L)
    (hf : ∀ f, W - 2*U ≤ score f)
    (hsucc : ∀ f, (∀ k, (count (active k) zs f : ℚ) ≤ (1-5*η)*L) → W ≤ score f) :
    (W:ℝ) - 2*U*Fintype.card β * Real.exp (-(η:ℝ)^2*L/2) ≤ g.value := by
  let D := law zs hz
  let bad := fun k => excess (active k) zs L η
  have hb (f : ι → Bool) (k : β) : 0 ≤ bad k f := by
    unfold bad excess
    split <;> norm_num
  have point (f : ι → Bool) : W - 2*U*(∑ k, bad k f) ≤ score f := by
    by_cases h : ∀ k, (count (active k) zs f : ℚ) ≤ (1-5*η)*L
    · exact (sub_le_self W (mul_nonneg (by positivity) (sum_nonneg fun k _ => hb f k))).trans
        (hsucc f h)
    · obtain ⟨k,hk⟩ := not_forall.mp h
      have hbad : bad k f = 1 := ite_eq_left (lt_of_not_ge hk)
      have hm : 1 ≤ ∑ j, bad j f :=
        hbad.symm.le.trans (single_le_sum (f := fun j => bad j f) (fun j _ => hb f j) (mem_univ k))
      exact (sub_le_sub_left (le_mul_of_one_le_right (by positivity) hm) W).trans (hf f)
  have he := (D.avg_mono point).trans (play.dominates D (fun _ _ _ => rfl))
  rw [D.avg_sub (fun _ => W) (fun f => 2*U*(∑ k, bad k f)),D.avg_const,D.avg_scale,
    D.avg_sum bad] at he
  have ht : ∑ k, (D.avg (bad k) : ℝ) ≤
      (Fintype.card β:ℝ) * Real.exp (-(η:ℝ)^2*L/2) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun k _ => upper_tail (active k) zs hη h1 hL hz (hs k))
  rw [mul_assoc (2*(U:ℝ))]
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ht (by positivity)) _)
  exact_mod_cast he

/-- P may be the ceiling of N/η and d the depth required for P leaves. -/
theorem exponential_budget {P d : ℕ} (hP : 2 ≤ P) (hd : P ≤ 2^d)
    (hL : (16:ℚ)*d ≤ η^2*L) :
    (P:ℝ)^4 ≤ Real.exp ((η:ℝ)^2*L) ∧
    Real.exp (-(η:ℝ)^2*L/2) ≤ 1/(P:ℝ)^8 := by
  have hp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have he : (16:ℝ)*d ≤ (η:ℝ)^2*L := by exact_mod_cast hL
  have hl : Real.log P ≤ (d:ℝ) := by
    have hu := Real.log_le_log hp (by exact_mod_cast hd : (P:ℝ) ≤ 2^d)
    rw [Real.log_pow] at hu
    apply hu.trans
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  constructor
  · rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) d]
  · rw [← Real.le_log_iff_exp_le (by positivity),one_div,Real.log_inv,Real.log_pow]
    norm_num
    linarith

theorem deductions {P N : ℕ} (hη : 0 < η) (h1 : η ≤ 1/32)
    (hP : 2 ≤ P) (hN : (N:ℚ) ≤ η*P)
    (hw : 0 ≤ W) (_hu : 0 ≤ U) (hu' : U ≤ N*W)
    (hn : Fintype.card β ≤ N^2) :
    U/P^4 * Fintype.card β ≤ η*W ∧ 2*U*Fintype.card β/P^8 ≤ η*W := by
  have hp : (2:ℚ) ≤ P := by exact_mod_cast hP
  have hp' : (0:ℚ) < P := by linarith
  have hnp : (N:ℚ) ≤ P := hN.trans (mul_le_of_le_one_left hp'.le (by linarith))
  have hk : (Fintype.card β:ℚ) ≤ (P:ℚ)^2 :=
    (show (Fintype.card β:ℚ) ≤ (N:ℚ)^2 by exact_mod_cast hn).trans
      (pow_le_pow_left₀ (by positivity) hnp 2)
  have haux : U * Fintype.card β ≤ η * W * (P:ℚ)^3 := by
    have hut := hu'.trans (mul_le_mul_of_nonneg_right hN hw)
    exact (mul_le_mul hut hk (by positivity) (by positivity)).trans_eq (by ring)
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact haux.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : (1:ℚ) ≤ P) (by decide)) (by positivity))
  · rw [div_le_iff₀ (by positivity)]
    have hp5 : (2:ℚ) ≤ (P:ℚ)^5 := hp.trans
      (by simpa using pow_le_pow_right₀ (by linarith : (1:ℚ) ≤ P) (show 1 ≤ 5 by decide))
    linarith [mul_le_mul_of_nonneg_left hp5 (by positivity : 0 ≤ η*W*(P:ℚ)^3)]

variable [DecidableEq β] {ok : α → Prop} [DecidablePred ok]

/-- Comparison and selection combined. The path reward R₀ is retained
without a multiplicative loss. The reference W is the fractional task profit. -/
theorem guarantee {P d N : ℕ} {R₀ : ℚ}
    (valid : Valid η L R U ok (fun _ => 0) (fun _ => 0) g)
    (play : Replay zs univ g score)
    (hη : 0 < η) (h1 : η ≤ 1/32) (hL : 0 ≤ L)
    (hP : 2 ≤ P) (hN : (N:ℚ) ≤ η*P) (hd : P ≤ 2^d) (hdL : (16:ℚ)*d ≤ η^2*L)
    (hw : 0 ≤ W) (hu : 0 ≤ U) (hu' : U ≤ N*W)
    (hn : Fintype.card β ≤ N^2)
    (hz : ∀ i, 0 ≤ zs i) (hs : ∀ k, ∑ i ∈ active k, zs i ≤ (1-6*η)*L)
    (hf : ∀ f, R₀+(1-9*η)*W - 2*U ≤ score f)
    (hsucc : ∀ f, (∀ k, (count (active k) zs f : ℚ) ≤ (1-5*η)*L) →
      R₀+(1-9*η)*W ≤ score f) :
    R₀+(1-11*η)*W ≤ returned ok R (run η (U/P^4) g (fun _ => 1)) := by
  obtain ⟨hb,ht⟩ := exponential_budget hP hd hdL
  obtain ⟨ha,hc⟩ := deductions hη h1 hP hN hw hu hu' hn
  have hp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hup : (0:ℝ) ≤ U := by exact_mod_cast hu
  have hcost : (U:ℝ) ≤ ((U/P^4:ℚ):ℝ) * Real.exp ((η:ℝ)^2*L) := by
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [div_mul_cancel₀ _ (by positivity)]
  have he := valid.initial hη h1 hL (by positivity) hcost
  have lower := play.lower hη h1 hL hu hz hs hf hsucc
  have hm := (sub_le_sub_left (mul_le_mul_of_nonneg_left ht
    (by positivity : (0:ℝ) ≤ 2*U*Fintype.card β)) ((R₀+(1-9*η)*W:ℚ):ℝ)).trans lower
  rw [← mul_div_assoc,mul_one] at hm
  have hm' : R₀+(1-9*η)*W - 2*U*Fintype.card β/P^8 ≤ g.value := by exact_mod_cast hm
  exact le_trans (by linarith) he

end Game
end SAP.Cells
