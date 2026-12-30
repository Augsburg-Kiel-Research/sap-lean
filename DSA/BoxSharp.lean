/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxCompute

@[expose] public section

/-!
# Logarithmic loss for equal-height boxing

Keep the binary logarithm in the marked-slot budget. A band has
accuracy p(j+1)², so its loss divided by the band width grows only
polynomially in j. The telescoping tail controls every finite depth.
-/

namespace DSA.Box.Sharp

variable {p b k : ℕ} {h : ℚ}

theorem size_bound (hb : b ≤ 4*p) (j : ℕ) :
    b*accuracy p j*accuracy p j ≤ 4*p^3*(j+1)^4 := by
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)).trans
  unfold accuracy
  exact le_of_eq (by ring)

theorem levels_bound (hb : b ≤ 4*p) (j : ℕ) :
    levels (b*accuracy p j*accuracy p j) ≤ 28*(p.log2+1)*(j+1) := by
  let m := b*accuracy p j*accuracy p j
  have he : m ≤ 2^(2 + (p.log2+1)*3 + (j+1)*4) := by
    rw [pow_add,pow_add,pow_mul,pow_mul]
    apply (size_bound hb j).trans
    have hj : j+1 ≤ 2^(j+1) := Nat.lt_two_pow_self.le
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left Nat.lt_log2_self.le 3)) (Nat.pow_le_pow_left hj 4)
  have hl : m.log2 ≤ 2 + (p.log2+1)*3 + (j+1)*4 := by
    by_cases hm : m = 0
    · simp [hm]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le hm).trans he)
  change 8 + (m.log2+1)*2 ≤ _
  nlinarith

theorem loss_bound (hp : 0 < p) (hb : b ≤ 4*p) (j : ℕ) :
    loss b (accuracy p j) ≤ 676*p^3*(p.log2+1)*(j+1)^8 := by
  have hs : b ≤ b*accuracy p j*accuracy p j := by
    have ha := accuracy_pos hp j
    exact (Nat.le_mul_of_pos_right _ ha).trans (Nat.le_mul_of_pos_right _ ha)
  have hu := size_bound hb j
  have hv := levels_bound hb j
  let z := 4*p^3*(j+1)^4
  let w := (p.log2 + 1)*(j+1)
  have hbw : b ≤ z*w := (hs.trans hu).trans (Nat.le_mul_of_pos_right _ (by unfold w; positivity))
  have hd : budget (b*accuracy p j*accuracy p j) ≤ 2*z*(28*w) := by
    unfold budget
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) (by unfold w; rwa [← mul_assoc])
  calc
    _ ≤ 3*(2*z*(28*w)) + z*w := Nat.add_le_add (Nat.mul_le_mul_left _ hd) hbw
    _ = 676*p^3*(p.log2+1)*(j+1)^5 := by unfold z w; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem amp_five (hp : 2 ≤ p) (j : ℕ) : amp p j ≤ 5 := by
  have hh : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hu : 8 / (p:ℚ) ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith [amp_le p j]

theorem amp_change (hp : 2 ≤ p) (j : ℕ) :
    amp p j + 4 / (accuracy p j:ℚ) ≤ amp p (j+1) := by
  have hp0 : 0 < (p:ℚ) := by exact_mod_cast (show 0 < p by omega)
  unfold amp accuracy
  push_cast
  field_simp
  nlinarith

def scale (p j : ℕ) := if 8 ≤ p then amp p j else amp p j ^ 3

theorem scale_bound (hp : 2 ≤ p) (j : ℕ) : 1 ≤ scale p j ∧ scale p j ≤ 125 := by
  unfold scale
  split
  · exact ⟨amp_ge _ _,(amp_five hp j).trans (by norm_num)⟩
  · exact ⟨one_le_pow₀ (amp_ge _ _), (pow_le_pow_left₀ (zero_le_one.trans (amp_ge _ _))
      (amp_five hp j) 3).trans (by norm_num)⟩

theorem scale_step (hp : 2 ≤ p) (j : ℕ) :
    scale p j * (1 + 2 / (accuracy p j : ℚ)) ≤ scale p (j+1) := by
  unfold scale
  split
  · exact amp_step (by assumption) j
  let a := amp p j
  let d := 2 / (accuracy p j:ℚ)
  have hd : 0 ≤ d := by unfold d; positivity
  have ha : 0 ≤ a := zero_le_one.trans (amp_ge _ _)
  have he : a + 2*d ≤ amp p (j+1) := by
    convert amp_change hp j using 1
    unfold d a
    ring
  calc
    _ = a^3 + a^2 * (a*d) := by unfold a d; ring
    _ ≤ a^3 + a^2 * (6*d) := add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((amp_five hp j).trans (by norm_num)) hd)
        (sq_nonneg _)) _
    _ ≤ (a + 2*d)^3 := by
      have h := add_nonneg (show 0 ≤ 12*a*d^2 by positivity) (show 0 ≤ 8*d^3 by positivity)
      linarith
    _ ≤ _ := pow_le_pow_left₀ (by positivity) he 3

def rate (p : ℕ) : ℚ := 1 + (if 8 ≤ p then 10 else 1100) / p

theorem scale_inflation (hp : 2 ≤ p) (j : ℕ) :
    scale p j * inflation p ≤ rate p := by
  by_cases h : 8 ≤ p
  · simpa only [scale,rate,ite_eq_left h] using amp_inflation h j
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hp'' : (p:ℚ) ≤ 7 := by exact_mod_cast (show p ≤ 7 by omega)
  have he : inflation p ≤ 5/4 := by
    have : 1 / (2*(p:ℚ)) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    unfold inflation
    linarith
  apply (mul_le_mul (scale_bound hp j).2 he (by unfold inflation; positivity)
    (by norm_num)).trans
  rw [rate,ite_eq_right h]
  have hx : 1100/7 ≤ 1100/(p:ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) hp''
  linarith

def tail (p : ℕ) (h : ℚ) (j : ℕ) :=
  84500*h*(p:ℚ)^3*((p.log2:ℚ)+1)*(tailPoly j / 2^j)

theorem tail_nonneg (hh : 0 ≤ h) (p j : ℕ) : 0 ≤ tail p h j := by
  unfold tail tailPoly
  positivity

theorem tail_identity (p : ℕ) (h : ℚ) (j : ℕ) :
    tail p h (j+1) + 84500 * (p:ℚ)^3 * ((p.log2:ℚ)+1) * ((j:ℚ)+1)^8 * (h / 2^j) =
      tail p h j := by
  unfold tail
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  have hstep : tailPoly ((j:ℚ)+1) = 2*tailPoly j - 2*((j:ℚ)+1)^8 := by
    linarith [tail_step j]
  rw [hstep]
  ring

theorem tail_loss (hp : 2 ≤ p) (hh : 0 < h) (hk : 2*p ≤ k) (hb : b ≤ 4*p) (j : ℕ) :
    tail p h (j+1) + scale p j * (loss b (accuracy p j) * width p h k j) ≤ tail p h j := by
  have hp0 : 0 < p := by omega
  have hu : (loss b (accuracy p j):ℚ) ≤
      676*(p:ℚ)^3*((p.log2:ℚ)+1)*((j:ℚ)+1)^8 := by exact_mod_cast loss_bound hp0 hb j
  have hw := width_pos hp0 hh (by omega : 0 < k) j
  rw [← tail_identity p h j]
  apply add_le_add_right
  apply (mul_le_mul (scale_bound hp j).2
    (mul_le_mul hu (width_bound hp0 hh hk j) hw.le (by positivity)) (by positivity)
    (by norm_num)).trans
  exact le_of_eq (by ring)

theorem total_tail (p : ℕ) (hh : 0 ≤ h) :
    (2*p:ℚ) * tail p h 0 ≤ 4*10^11*h*(p:ℚ)^4*((p.log2:ℚ)+1) := by
  have hw : 0 ≤ h*(p:ℚ)^4*((p.log2:ℚ)+1) := by positivity
  unfold tail tailPoly
  norm_num
  linarith

end DSA.Box.Sharp
