/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxComposition
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Height bands and the error budget

Round only once, then carry boxes in pairs to the next band. We use a
rational telescoping majorant for the cumulative multiplier and a polynomial
identity for the additive tail. Thus all bounds apply to every finite number
of bands without a summability assumption.
-/

namespace DSA.Box

def block (p : ℕ) (h : ℚ) : ℚ := 2*p*h
def width (p : ℕ) (h : ℚ) (k j : ℕ) : ℚ := block p h / k / 2^j
def inflation (p : ℕ) : ℚ := 1 + 1 / (2*(p : ℚ))
def Match (p : ℕ) (h : ℚ) (k j : ℕ) (x : ℚ) : Prop :=
  x ≤ width p h k j ∧ width p h k j ≤ inflation p * x

variable {p k j : ℕ} {h x : ℚ}

theorem width_pos (hp : 0 < p) (hh : 0 < h) (hk : 0 < k) (j : ℕ) :
    0 < width p h k j := by unfold width block; positivity

theorem width_bound (hp : 0 < p) (hh : 0 < h) (hk : 2*p ≤ k) (j : ℕ) :
    width p h k j ≤ h / 2^j := by
  have hkp : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀' hkp,block]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le

theorem width_unit (p : ℕ) (h : ℚ) (hk : 0 < k) :
    k * width p h k 0 = block p h := by
  have hkp : 0 < (k : ℚ) := by exact_mod_cast hk
  unfold width
  field_simp

theorem width_double (p : ℕ) (h : ℚ) (k j : ℕ) :
    2 * width p h k (j+1) = width p h k j := by
  unfold width
  rw [pow_succ]
  ring

/-- The factor k is chosen from the same 2p consecutive integers in every band. -/
theorem match_exists (hp : 0 < p) (hx : 0 < x) (hh : x ≤ h) :
    ∃ k, 2*p ≤ k ∧ k < 4*p ∧ ∃ j, Match p h k j x := by
  have hhp := hx.trans_le hh
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near ((one_le_div hx).mpr hh) (show (1 : ℚ) < 2 by norm_num)
  rw [le_div_iff₀ hx] at hlo
  rw [div_lt_iff₀ hx,pow_succ] at hhi
  let z := block p h / (2^j*x)
  have hz : 0 < (2:ℚ)^j*x := by positivity
  have hpp : 0 < (p : ℚ) := by exact_mod_cast hp
  have low : 2*(p:ℚ) ≤ z := by
    rw [le_div_iff₀ hz,block,← mul_assoc]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hlo (show (0:ℚ) ≤ 2*p by positivity)
  have high : z < 4*(p:ℚ) := by
    rw [div_lt_iff₀ hz,block]
    convert mul_lt_mul_of_pos_left hhi (show (0:ℚ) < 2*p by positivity) using 1
    ring
  let k := ⌊z⌋₊
  have hz0 : 0 ≤ z := (by positivity : (0 : ℚ) ≤ 2*p).trans low
  have hk : 2*p ≤ k := Nat.le_floor (by push_cast; exact low)
  have hk' : (k : ℚ) < 4*p := (Nat.floor_le hz0).trans_lt high
  have hkp : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  refine ⟨k,hk,by exact_mod_cast hk',j,?_⟩
  have he : width p h k j = z / k * x := by unfold width z; field_simp
  rw [Match,he]
  have h₁ : 1 ≤ z / k := (one_le_div hkp).mpr (Nat.floor_le hz0)
  have h₂ : z / k ≤ inflation p := by
    apply le_trans (div_le_div_of_nonneg_right (Nat.lt_floor_add_one z).le hkp.le)
    change ((k : ℚ) + 1) / k ≤ 1 + 1 / (2*(p : ℚ))
    rw [add_div,div_self hkp.ne']
    exact add_le_add_right (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast hk)) _
  exact ⟨le_mul_of_one_le_left hx.le h₁, mul_le_mul_of_nonneg_right h₂ hx.le⟩

def accuracy (p j : ℕ) := p * (j+1)^2

def amp (p j : ℕ) : ℚ := 1 + (8 / (p : ℚ)) * (j / ((j : ℚ)+1))

theorem amp_ge (p j : ℕ) : 1 ≤ amp p j := by
  unfold amp
  exact le_add_of_nonneg_right (by positivity)

theorem amp_le (p j : ℕ) : amp p j ≤ 1 + 8 / (p : ℚ) := by
  unfold amp
  apply add_le_add_right
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

theorem amp_two (hp : 8 ≤ p) (j : ℕ) : amp p j ≤ 2 := by
  have h : (8 : ℚ) ≤ p := by exact_mod_cast hp
  have hf : 8 / (p : ℚ) ≤ 1 := (div_le_one (by linarith)).mpr h
  linarith [amp_le p j]

theorem amp_step (hp : 8 ≤ p) (j : ℕ) :
    amp p j * (1 + 2 / (accuracy p j : ℚ)) ≤ amp p (j+1) := by
  have hpp : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  rw [mul_add,mul_one]
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (amp_two hp j)
    (show (0 : ℚ) ≤ 2 / accuracy p j by positivity)) _)
  unfold amp accuracy
  push_cast
  field_simp
  nlinarith

theorem amp_inflation (hp : 8 ≤ p) (j : ℕ) :
    amp p j * inflation p ≤ 1 + 10 / (p : ℚ) := by
  have hpp : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  rw [inflation,mul_add,mul_one]
  refine (add_le_add (amp_le p j) (mul_le_mul_of_nonneg_right (amp_two hp j)
    (show (0:ℚ) ≤ 1 / (2*p) by positivity))).trans ?_
  field_simp
  linarith

/-- F(j)/2^j minus F(j+1)/2^(j+1) is (j+1)^8 / 2^j. -/
def tailPoly (z : ℚ) : ℚ :=
  2183340 + 1513376*z + 524496*z^2 + 121184*z^3 + 21000*z^4 +
    2912*z^5 + 336*z^6 + 32*z^7 + 2*z^8

theorem tail_step (z : ℚ) : tailPoly (z+1) + 2*(z+1)^8 = 2*tailPoly z := by
  unfold tailPoly
  ring

def slack (p : ℕ) (h : ℚ) (j : ℕ) : ℚ :=
  2336*h*(p : ℚ)^6 * (tailPoly j / 2^j)

theorem slack_nonneg (hh : 0 ≤ h) (p j : ℕ) : 0 ≤ slack p h j := by
  unfold slack tailPoly
  positivity

theorem slack_step (p : ℕ) (h : ℚ) (j : ℕ) :
    slack p h (j+1) + 2336 * (p : ℚ)^6 * ((j:ℚ)+1)^8 * (h / 2^j) = slack p h j := by
  unfold slack
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  have hw : tailPoly ((j:ℚ)+1) = 2*tailPoly j - 2*((j:ℚ)+1)^8 := by
    linarith [tail_step j]
  rw [hw]
  ring

theorem accuracy_pos (hp : 0 < p) (j : ℕ) : 0 < accuracy p j := by
  unfold accuracy
  positivity

theorem slack_loss {b : ℕ} (hp : 8 ≤ p) (hh : 0 < h) (hk : 2*p ≤ k)
    (hb : 0 < b) (hbp : b ≤ 4*p) (j : ℕ) :
    slack p h (j+1) + amp p j * (loss b (accuracy p j) * width p h k j) ≤ slack p h j := by
  have hp0 : 0 < p := by omega
  have hk0 : 0 < k := by omega
  have hl : (loss b (accuracy p j) : ℚ) ≤ 73 * (4*(p:ℚ))^2 * (accuracy p j : ℚ)^4 := by
    have hl := loss_le hb (accuracy_pos hp0 j)
    have h₁ := Nat.pow_le_pow_left hbp 2
    have h₂ := hl.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 73 h₁))
    exact_mod_cast h₂
  rw [← slack_step p h j]
  apply add_le_add_right
  have hw := width_pos hp0 hh hk0 j
  apply le_trans (mul_le_mul (amp_two hp j)
    (mul_le_mul hl (width_bound hp0 hh hk j) hw.le (by positivity)) (by positivity) (by norm_num))
  unfold accuracy
  push_cast
  exact le_of_eq (by ring)

theorem total_slack (p : ℕ) (hh : 0 ≤ h) :
    (2*p : ℚ)*slack p h 0 ≤ 10^13 * h * (p : ℚ)^7 := by
  unfold slack tailPoly
  have hw := mul_nonneg hh (pow_nonneg (Nat.cast_nonneg (α := ℚ) p) 7)
  norm_num
  linarith

end DSA.Box
