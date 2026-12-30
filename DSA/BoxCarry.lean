/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxOffsets

@[expose] public section

/-!
# Executable rounding and pair carries

The band of a height is the binary logarithm of the integer part of
the height ratio. No iteration up to the ratio itself is necessary.
-/

namespace DSA.Box.Algorithm

def level (h x : ℚ) := (⌊h / x⌋₊).log2

def denominator (p : ℕ) (h x : ℚ) := ⌊block p h / (2 ^ level h x * x)⌋₊

variable {p k n : ℕ} {h x : ℚ}

theorem round_spec (hp : 0 < p) (hx : 0 < x) (hh : x ≤ h) :
    2*p ≤ denominator p h x ∧ denominator p h x < 4*p ∧
      Match p h (denominator p h x) (level h x) x := by
  let j := level h x
  have hhx : 1 ≤ h/x := (one_le_div hx).mpr hh
  have hn : 1 ≤ ⌊h/x⌋₊ := Nat.le_floor (by simpa using hhx)
  have hlo : (2:ℚ)^j ≤ h/x :=
    (show (2:ℚ)^j ≤ (⌊h/x⌋₊ : ℚ) by
      exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt hn)).trans (Nat.floor_le (by linarith))
  have hhi : h/x < (2:ℚ)^(j+1) := by
    exact_mod_cast (Nat.floor_lt (by linarith : 0 ≤ h/x)).mp
      (show ⌊h/x⌋₊ < 2^(j+1) from Nat.lt_log2_self)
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
  change 2*p ≤ k ∧ k < 4*p ∧ Match p h k j x
  refine ⟨hk,by exact_mod_cast hk',?_⟩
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

variable {ι : Type} {X : Instance ι} {xs ys : List ι} {v : Trays ι}

def sing (xs : List ι) : Trays ι := ⟨singles xs,fun _ _ => 0⟩

theorem sing_spec (hm : ∀ i ∈ xs, Match p h k n (X.height i)) :
    Good X (width p h k n) xs (sing xs) := by
  refine ⟨(singleton_cover hm).1.perm,?_,?_⟩
  · intro l hl
    exact ((singleton_cover hm).1.packed l hl).1
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    exact ⟨by simp [sing],by simpa [sing] using (hm i hi).1,by simp⟩

variable [DecidableEq ι]

def carry (X : Instance ι) (p : ℕ) (h : ℚ) (k : ℕ) : ℕ → List ι → Trays ι → Trays ι
  | 0, xs, v => lift X (width p h k 0) k (accuracy p 0) (join v (sing xs))
  | n+1, xs, v =>
    let q := fun i => decide (level h (X.height i) = n+1)
    let now := xs.filter q
    let later := xs.filter (fun i => !q i)
    let step := lift X (width p h k (n+1)) 2 (accuracy p (n+1)) (join v (sing now))
    carry X p h k n later step

theorem carry_spec (hp : 8 ≤ p) (hh : 0 < h) (hk : 2*p ≤ k) (hk' : k < 4*p)
    (n : ℕ) (hg : Good X (width p h k n) ys v)
    (hm : ∀ i ∈ xs, level h (X.height i) ≤ n ∧
      Match p h k (level h (X.height i)) (X.height i)) :
    Good X (block p h) (ys ++ xs) (carry X p h k n xs v) ∧ ∀ t,
      charge X (block p h) (carry X p h k n xs v).groups t + slack p h (n+1) ≤
      amp p (n+1) * (charge X (width p h k n) v.groups t + inflation p * amount X xs t) +
        slack p h 0 := by
  have hp0 : 0 < p := by omega
  have hk0 : 0 < k := by omega
  have hr : 0 ≤ inflation p := by unfold inflation; positivity
  induction n generalizing xs ys v with
  | zero =>
    have hz (i : ι) (hi : i ∈ xs) : Match p h k 0 (X.height i) := by
      obtain ⟨hj,hij⟩ := hm i hi
      exact (Nat.eq_zero_of_le_zero hj) ▸ hij
    have ha := hg.join (sing_spec hz) (List.Perm.refl _)
    have hadd := (add_singles hg.cover hz).2
    obtain ⟨hout,hload⟩ := lift_spec ha (width_pos hp0 hh hk0 0) hk0 (accuracy_pos hp0 0)
    rw [width_unit p h hk0] at hout hload
    rw [carry]
    refine ⟨hout,fun t => ?_⟩
    have hu := charge_nonneg X (width_pos hp0 hh hk0 0).le v.groups t
    have hv := mul_nonneg hr (amount_nonneg X xs t)
    have hstep := step_bound hp hh hk hk0 hk'.le 0 (hadd t) (add_nonneg hu hv)
      (w := 0) le_rfl (hload t)
    have h₀ : amp p 0 = 1 := by simp [amp]
    simpa only [h₀,add_zero,one_mul] using hstep
  | succ n ih =>
    let q := fun i => decide (level h (X.height i) = n+1)
    let now := xs.filter q
    let later := xs.filter (fun i => !q i)
    have hpart : (now ++ later).Perm xs := List.filter_append_perm q xs
    have hnow (i : ι) (hi : i ∈ now) : Match p h k (n+1) (X.height i) := by
      rw [← (show level h (X.height i) = n+1 from of_decide_eq_true (List.mem_filter.mp hi).2)]
      exact (hm i (List.mem_filter.mp hi).1).2
    have hlater (i : ι) (hi : i ∈ later) :
        level h (X.height i) ≤ n ∧ Match p h k (level h (X.height i)) (X.height i) := by
      obtain ⟨hi',hne⟩ := List.mem_filter.mp hi
      obtain ⟨hj,hij⟩ := hm i hi'
      simp only [q,Bool.not_eq_true',decide_eq_false_iff_not] at hne
      exact ⟨by omega,hij⟩
    have ha := hg.join (sing_spec hnow) (List.Perm.refl _)
    have hadd := (add_singles hg.cover hnow).2
    have hw := width_pos hp0 hh hk0 (n+1)
    obtain ⟨hc,hl⟩ := lift_spec ha hw (show 0 < 2 by omega) (accuracy_pos hp0 (n+1))
    rw [Nat.cast_ofNat,width_double] at hc hl
    obtain ⟨hout,hload⟩ := ih hc hlater
    have he : ((ys ++ now) ++ later).Perm (ys ++ xs) := by
      rw [List.append_assoc]
      exact hpart.append_left _
    rw [carry]
    refine ⟨⟨hout.perm.trans he,hout.nonempty,hout.inside⟩,fun t => ?_⟩
    have hu := charge_nonneg X hw.le v.groups t
    have hv := mul_nonneg hr (amount_nonneg X now t)
    have hstep := step_bound hp hh hk (show 0 < 2 by omega) (by omega) (n+1)
      (hadd t) (add_nonneg hu hv) (mul_nonneg hr (amount_nonneg X later t)) (hl t)
    rw [amount_split X hpart]
    change charge X (block p h) (carry X p h k n later
      (lift X (width p h k (n+1)) 2 (accuracy p (n+1)) (join v (sing now)))).groups t + _ ≤ _
    linarith [hload t]

end DSA.Box.Algorithm
