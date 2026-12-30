/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsReceiver

@[expose] public section

/-! A dyadic mesh finer than the geometric margins. The thresholds use the exact small-task bound of the fixed-cell lemma. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

set_option exponentiation.threshold 2048

def mesh : Grid where
  n := 2^450
  γ := 1/2^450
  pos := by norm_num
  small := by norm_num
  unit := by norm_num

def accuracy : ℚ := 1/2^100
def rate : ℚ := 1/2^92
def weight : ℚ := 1-4*rate
def tiny : ℝ := 1/2^903
abbrev Cell := Bool × mesh.Cell

theorem rate_eq : (rate:ℝ) = err := by rw [err_eq]; norm_num [rate]

theorem threshold : (1:ℚ)/2^1596 ≤ Cells.delta accuracy * mesh.γ / 2 := by
  rw [Cells.delta_eq]
  norm_num [mesh,accuracy]

theorem weight_pos : 0 < weight := by norm_num [weight,rate]
theorem weight_le : weight ≤ 1 := by norm_num [weight,rate]
theorem mass_width (k : ℤ) :
    weight*((1+3*rate)*mesh.step k) ≤ mesh.width k := by
  have hh : weight*(1+3*rate) ≤ (1-4*mesh.γ)*(1+mesh.γ^2) := by
    norm_num [weight,rate,mesh]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh.trans mesh.load_ratio) (mesh.step_pos _).le

theorem cap_width (k : ℤ) : (1/2^1596)*pow2 k ≤ Cells.delta accuracy * mesh.width k := by
  have hd : 0 < Cells.delta accuracy := Cells.delta_pos (by norm_num [accuracy])
    (by norm_num [accuracy])
  refine (mul_le_mul_of_nonneg_right threshold (positive k).le).trans ?_
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mesh.ratio_low
    (mesh.step_pos k).le) hd.le
  unfold Grid.width
  unfold Grid.step at h ⊢
  linarith only [h]

theorem sub_width (k : ℤ) : (1/2^559)*pow2 k ≤ rate/8*mesh.step k := by
  rw [Grid.step,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [mesh,rate]) (positive _).le

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

structure Target (i : ι) (d : Bool) (x : ℝ) : Prop where
  lo : tiny*Q.scale i ≤ x
  hi : x ≤ 2*Q.scale i
  size : Q.z i ≤ 3*x
  free : Q.Free i d ((1-8*(mesh.γ:ℝ))*x) x
  source : (Q.D i = d ∧ Q.location i = x) ∨ Q.z i ≤ x/2^562

variable {Q} {i : ι} {d : Bool} {x : ℝ}

theorem ordinary (hi : Q.Near i) (h : tiny*Q.scale i ≤ Q.location i) :
    Q.Target i (Q.D i) (Q.location i) := by
  obtain ⟨hl,hu,hm⟩ := image_bounds hi.1
  have hz := (elevated hi.1).1.trans_le (elevated hi.1).2.1
  refine ⟨h,by linarith only [hu,scale_lower hi],by linarith only [hl],⟨?_,?_⟩,.inl ⟨rfl,rfl⟩⟩
  · intro A hA
    linarith only [hm,hz,touch_image hi.1 hA]
  · intro ha j hj
    rcases avoid_image hi.1 ha hj with he|he
    · exact .inl (by linarith only [he,hm,hz])
    right
    have hg : (mesh.γ:ℝ) = 1/2^450 := by norm_num [mesh]
    rw [hg]
    linarith only [he,hu,hm,hz]

theorem relocated (hi : Q.Near i) (h : Q.location i < tiny*Q.scale i) (hr : Q.Receiver i d x) :
    Q.Target i d x := by
  have hp := scale_pos hi
  have hh := hr.low
  unfold ρ at hh
  have hs : Q.z i ≤ x/2^562 := by
    unfold tiny at h
    linarith only [hp,h,hh,(image_bounds hi.1).1]
  refine ⟨?_,?_,?_,⟨?_,?_⟩,.inr hs⟩
  · unfold tiny; linarith only [hp,hh]
  · linarith only [hp,hr.high]
  · linarith only [hp,hh,hs]
  · intro A hA
    have he := hr.free.room A hA
    unfold ρ at he
    linarith only [he,hp]
  · intro ha j hj
    rcases hr.free.clear ha j hj with he|he
    · unfold ρ at he; exact .inl (by linarith only [he,hp])
    right
    have hg : (mesh.γ:ℝ) = 1/2^450 := by norm_num [mesh]
    rw [hg]
    unfold ρ at he
    linarith only [he,hr.high,hp]

theorem target (hr : 2*Q.P.r < Q.X.capacity) (hi : Q.Near i) :
    ∃ d x, Q.Target i d x := by
  rcases le_or_gt (tiny*Q.scale i) (Q.location i) with h|h
  · exact ⟨_,_,ordinary hi h⟩
  obtain ⟨d,x,hx⟩ := receiver hr hi
  exact ⟨d,x,relocated hi h hx⟩

end View
end
end SAP.Quantitative.Saturation
