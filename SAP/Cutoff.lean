/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Widths
public import SAP.QuantitativeTrials
public import SAP.Witness

@[expose] public section

/-! The finite strip trials in units of the input capacity. Expressing the
very small parameters as powers avoids materializing them in the proofs. -/
namespace SAP.Quantitative
namespace Cutoff
open Slit Cells

def n : ℕ := 2^150
def e : ℚ := 1/n
def η : ℚ := e/32
def D (k : ℕ) : ℚ := (1/2:ℚ)^(exponent k)
def σ : ℚ := (1/2:ℚ)^(2^223)
def band (k : ℕ) : ℚ := e^4*(D k)^2
def slit (k : ℕ) : ℚ := e*D k/4000

theorem cast_e : (e:ℝ) = f := by norm_num [e,n,f]
theorem cast_D (k : ℕ) : (D k:ℝ) = d k := by simp [D,d,dyadic]
theorem cast_σ : (σ:ℝ) = sigma := by simp [σ,sigma,dyadic]
theorem cast_band (k : ℕ) : (band k:ℝ) = r k := by
  rw [band,Rat.cast_mul,Rat.cast_pow,Rat.cast_pow,cast_e,cast_D,r]

theorem sigma_bound : σ ≤ 1/2^2000 := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [cast_σ]
  have h : sigma ≤ dyadic 2000 := dyadic_anti.antitone (by norm_num : 2000 ≤ (2:ℕ)^223)
  simpa only [dyadic,one_div,inv_pow,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat] using h

theorem threshold : σ^2 * e^4 ≤ Cells.delta η * e/64000 := by
  have hs : 0 < σ := Rat.cast_pos (K := ℝ) |>.mp (cast_σ.symm ▸ sigma_pos)
  have he : 0 < e := by norm_num [e,n]
  have hu : σ ≤ 1 := (Rat.cast_le (K := ℝ)).mp (by rw [cast_σ,Rat.cast_one]; exact sigma_lt_one.le)
  have hb : (1:ℚ)/2^2000 ≤ Cells.delta η * e/64000 := by
    rw [delta_eq,show 2000 = 200*10 by rfl,pow_mul]
    norm_num [η,e,n]
  exact (mul_le_of_le_one_right (sq_nonneg σ) (pow_le_one₀ he.le (by norm_num [e,n]))).trans
    ((pow_le_of_le_one hs.le hu (by decide : 2 ≠ 0)).trans (sigma_bound.trans hb))

variable (k : ℕ) {C : ℚ}

theorem pos : 0 < D k := (Rat.cast_pos (K := ℝ)).mp (by rw [cast_D]; exact d_pos k)

theorem limit : D k ≤ 1/16 :=
  (Rat.cast_le (K := ℝ)).mp (by rw [cast_D]; simpa using d_le k)

theorem bands : 4*band k ≤ slit k := by
  have h := mul_le_mul_of_nonneg_right
    (show 4*e^4 ≤ e/4000 by norm_num [e,n]) (sq_nonneg (D k))
  have hd := pos k
  have hl := limit k
  have he : 0 ≤ e := by norm_num [e,n]
  unfold band slit
  linarith only [h,mul_le_mul_of_nonneg_left (show D k ^ 2 ≤ D k by nlinarith) he]

theorem trial (hc : 0 < C) :
    let a := D k*C
    let b := band k*C
    let u := slit k*C
    Trial C η a (width C a u b) b u (columns C a u b) (count C a) n ∧
      σ^2*b ≤ u ∧ σ^2*b ≤ Cells.delta η * width C a u b := by
  have hd := pos k
  have hl := limit k
  have he : 0 < e := by norm_num [e,n]
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/32 := by norm_num [η,e,n]
  have hb : 0 ≤ band k := by unfold band; positivity
  have hw : 0 < slit k := by unfold slit; positivity
  have hwd : slit k < D k := by
    unfold slit
    linarith [mul_lt_mul_of_pos_right (show e < 4000 by norm_num [e,n]) hd]
  have hbw : 4 * (n:ℚ) * (slit k*C) ≤ C := by
    have hn : (n:ℚ)*e = 1 := by norm_num [e,n]
    rw [← mul_assoc]
    apply mul_le_of_le_one_left hc.le
    unfold slit
    linarith only [hl,congrArg (· * D k) hn]
  have h4 : 4*(band k*C) ≤ slit k*C := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bands k) hc.le
  obtain ⟨p,hv⟩ := params hη hη' (mul_pos hd hc) (mul_le_of_le_one_left hc.le (by linarith))
    (mul_nonneg hb hc.le) (mul_pos hw hc) h4 (mul_lt_mul_of_pos_right hwd hc)
    (by norm_num [n]) hbw
  refine ⟨p,?_,?_⟩
  · have hs : 0 < σ := (Rat.cast_pos (K := ℝ)).mp (by rw [cast_σ]; exact sigma_pos)
    have hσ : σ^2 ≤ 1 := pow_le_one₀ hs.le ((Rat.cast_le (K := ℝ)).mp (by rw [cast_σ,Rat.cast_one]; exact sigma_lt_one.le))
    exact (mul_le_of_le_one_left (mul_nonneg hb hc.le) hσ).trans ((le_mul_of_one_le_left (mul_nonneg hb hc.le) (by norm_num : (1:ℚ) ≤ 4)).trans h4)
  · apply le_trans _ (mul_le_mul_of_nonneg_left hv (delta_pos hη hη').le)
    calc
      _ = (σ^2 * e^4) * ((D k)^2 * C) := by unfold band; ring
      _ ≤ (Cells.delta η * e/64000) * ((D k)^2 * C) :=
        mul_le_mul_of_nonneg_right threshold (by positivity)
      _ = _ := by unfold slit; field_simp; ring

end Cutoff
end SAP.Quantitative
