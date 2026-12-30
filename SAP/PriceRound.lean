/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceMap

@[expose] public section

/-! Move the tested width inward by eight to nine margins. The list
of divisions already used in the position trials is sufficiently fine. -/
namespace SAP.Quantitative.Price
open Position Position.Layer
open Tiny (clearance)
noncomputable section

theorem grid_bound : 4*grid.γ*K ≤ margin := by
  have h : grid.γ ≤ unit (2+320+601) := unit_anti (by decide)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) kp.le).trans ?_
  rw [unit_add,mul_assoc,mul_assoc (unit (2+320)),K,show unit 601*2^601 = 1 by simp [unit,one_div,inv_pow],mul_one,
    unit_add,← mul_assoc,show 4*unit 2 = 1 by norm_num [unit],one_mul]
  exact le_rfl

theorem round {s p : ℚ} (hp : 0 < p) (hs : s ≤ K*p) {x : ℝ}
    (hl : 0 ≤ x) (hu : x ≤ s) :
    ∃ c : Choice, x - margin*p/2 ≤ grid.split s c ∧
      (grid.split s c:ℝ) ≤ x + margin*p/2 := by
  obtain ⟨c,_,hb,ht⟩ := grid.rounded hl hu
  have h : 4*(grid.γ:ℝ)*s ≤ (margin:ℝ)*p := by
    have e : 4*grid.γ*s ≤ margin*p := by
      apply (mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) grid.pos.le)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right grid_bound hp.le
    exact_mod_cast e
  have hg := Rat.cast_pos (K := ℝ) |>.mpr grid.pos
  exact ⟨c,by linarith only [hb,h,mul_le_mul_of_nonneg_left hu hg.le],
    by linarith only [ht,h,mul_nonneg hg.le hl]⟩

variable {ι : Type} {P : Classes ι} {V : Plan} {y : ι → ℝ} {a : Bool}
    {r : ℕ} {j : ι} {k : ℤ}

structure Shift (P : Classes ι) (V : Plan) (y : ι → ℝ) (a : Bool)
    (j : ι) (k : ℤ) (c : Choice) : Prop where
  low : clearance P.X y a j - 9*margin*V.scale k ≤ side P.X (j,c) a
  high : (side P.X (j,c) a:ℝ) ≤ clearance P.X y a j - 8*margin*V.scale k

theorem shifted (hy : P.X.Fits P.s y) (hj : j ∈ P.H) (hc : Chosen P V y a r j k) :
    ∃ c, Shift P V y a j k c := by
  let x := clearance P.X y a j - 17/2*margin*V.scale k
  have hp := V.positive k
  have h := Rat.cast_le (K := ℝ) |>.mpr (mul_le_mul_of_nonneg_right msmall hp.le)
  push_cast at h
  have hm := mul_pos mpos (Rat.cast_pos (K := ℝ) |>.mpr hp)
  have hl : 0 ≤ x := by unfold x; linarith only [hc.low,h,hm]
  have hu : x ≤ P.residual j := by unfold x; linarith only [clearance_le hy hj a,hm]
  cases a
  · obtain ⟨c,hc,hd⟩ := round hp hc.cap hl hu
    exact ⟨c,⟨by exact le_trans (by unfold x; linarith) hc,
      by exact le_trans hd (by unfold x; linarith)⟩⟩
  · obtain ⟨c,hc,hd⟩ := round hp hc.cap (sub_nonneg.mpr hu) (sub_le_self _ hl)
    have hside : (side P.X (j,c) true:ℝ) = P.residual j - (grid.split (P.residual j) c:ℝ) :=
      Rat.cast_sub _ _
    unfold x at hc hd
    exact ⟨c,⟨by rw [hside]; linarith only [hd],by rw [hside]; linarith only [hc]⟩⟩

theorem side_sum (P : Classes ι) (j : ι) (c : Choice) (a : Bool) :
    (side P.X (j,c) a:ℝ)+side P.X (j,c) (!a) = P.residual j := by
  cases a <;> simp [side,Tiny.Layer.room,Classes.residual]

theorem Shift.other {c : Choice} (h : Shift P V y a j k c) :
    clearance P.X y (!a) j + 8*margin*V.scale k ≤ (side P.X (j,c) (!a):ℝ) := by
  linarith only [widths P y a j,side_sum P j c a,h.high]

end
end SAP.Quantitative.Price
