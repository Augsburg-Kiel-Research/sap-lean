/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Strip

@[expose] public section

/-! Rational choice of the central grid. The cell count depends only on
the relative height thresholds, independently of the input bit length. -/
namespace SAP.Slit

def count (C d : ℚ) : ℕ := ⌈C/d⌉₊
def columns (C d w r : ℚ) : ℕ := ⌈(2*(count C d:ℚ)+1)*(C-2*r)/(w-2*r)⌉₊
def width (C d w r : ℚ) : ℚ := (C-2*r)/columns C d w r

variable {C η d w r : ℚ} {n : ℕ}

theorem params (he : 0 < η) (he' : η ≤ 1/32) (hd : 0 < d) (hd' : d ≤ C)
    (hr : 0 ≤ r) (hw : 0 < w) (hwr : 4*r ≤ w) (hwd : w < d)
    (hn : 0 < n) (hb : 4*n*w ≤ C) :
    Trial C η d (width C d w r) r w (columns C d w r) (count C d) n ∧
      w*d/(16*C) ≤ width C d w r := by
  let q := count C d
  let m := columns C d w r
  let v := width C d w r
  have hc := hd.trans_le hd'
  have hu : 0 < w-2*r := by linarith
  have hspan : 0 < C-2*r := by linarith
  have hq : C ≤ q*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hq' : (q:ℚ)*d ≤ 2*C := by
    have h : (q:ℚ) < C/d+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [(lt_div_iff₀ hd).mp (show (q:ℚ)-1 < C/d by linarith)]
  have hm : (2*(q:ℚ)+1)*(C-2*r) ≤ m*(w-2*r) := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have hm' : (m:ℚ) < (2*(q:ℚ)+1)*(C-2*r)/(w-2*r)+1 := Nat.ceil_lt_add_one (by positivity)
  have hm0 : 0 < m := Nat.ceil_pos.mpr (by change 0 < (2*(q:ℚ)+1)*(C-2*r)/(w-2*r); positivity)
  have hm1 : 0 < (m:ℚ) := by exact_mod_cast hm0
  have hv : 0 < v := div_pos hspan hm1
  have fill : (m:ℚ)*v = C-2*r := mul_div_cancel₀ _ hm1.ne'
  have slack : (2*(q:ℚ)+1)*v ≤ w-2*r := by
    apply le_of_mul_le_mul_left _ hm1
    rw [mul_left_comm,fill]
    exact hm
  refine ⟨⟨he,he',hd,hv,hr,hw,hwd,hm0,hn,?_,hq,?_,hb⟩,?_⟩
  · change 2*r + m*v = C
    linarith
  · change 2*r + (2*(q:ℚ)+1)*v ≤ w
    linarith
  have h : ((m:ℚ)-1)*(w-2*r) < (2*(q:ℚ)+1)*(C-2*r) :=
    (lt_div_iff₀ hu).mp (by linarith)
  have h1 : (m:ℚ)*w ≤ (4*(q:ℚ)+6)*(C-2*r) := by
    linarith [mul_le_mul_of_nonneg_left hwr hm1.le]
  have h2 := mul_le_mul_of_nonneg_right h1 hd.le
  have h3 := mul_le_mul_of_nonneg_right (show (4*(q:ℚ)+6)*d ≤ 16*C by linarith) hspan.le
  apply (div_le_iff₀ (show (0:ℚ) < 16*C by positivity)).mpr
  change w*d ≤ v*(16*C)
  apply le_of_mul_le_mul_left _ hm1
  rw [← mul_assoc,← mul_assoc,fill]
  linarith only [h2,h3]

end SAP.Slit
