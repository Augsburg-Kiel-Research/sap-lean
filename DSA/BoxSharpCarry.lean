/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxSharp

@[expose] public section

/-!
# Sharp accounting through the carries

Charge each job its final multiplier on entry to the carry.
The remaining potential pays for the repeated operations on groups
already carried from finer bands.
-/

namespace DSA.Box.Sharp
open Algorithm

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {v : Trays ι}
    {xs ys : List ι} {p k n b : ℕ} {h : ℚ}

theorem one_band (hp : 2 ≤ p) (hh : 0 < h) (hk : 2*p ≤ k) (hb : 0 < b) (hu : b ≤ 4*p)
    (hg : Good X (width p h k n) ys v)
    (hw : ∀ i ∈ xs, Match p h k n (X.height i)) :
    let w := lift X (width p h k n) b (accuracy p n) (join v (sing xs))
    Good X (b*width p h k n) (ys ++ xs) w ∧ ∀ t,
      scale p n * charge X (b*width p h k n) w.groups t + tail p h (n+1) ≤
      scale p (n+1) * charge X (width p h k n) v.groups t + rate p * amount X xs t +
        tail p h n := by
  have hwid := width_pos (by omega : 0 < p) hh (by omega : 0 < k) n
  obtain ⟨he,hl⟩ := lift_spec (hg.join (sing_spec hw) (List.Perm.refl _)) hwid hb
    (accuracy_pos (by omega : 0 < p) n)
  refine ⟨he,fun t => ?_⟩
  let c := charge X (width p h k n) v.groups t
  let a := amount X xs t
  let w := lift X (width p h k n) b (accuracy p n) (join v (sing xs))
  let d := charge X (b*width p h k n) w.groups t
  let e := (loss b (accuracy p n):ℚ) * width p h k n
  let r := 1 + 2 / (accuracy p n:ℚ)
  have hc : 0 ≤ c := charge_nonneg _ hwid.le _ _
  have ha : 0 ≤ a := amount_nonneg _ _ _
  have hr : 0 ≤ r := by unfold r; positivity
  have hs := zero_le_one.trans (scale_bound hp n).1
  have hd : d ≤ r * (c + inflation p * a) + e :=
    (hl t).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      ((add_singles hg.cover hw).2 t) hr) _)
  have he' : tail p h (n+1) + scale p n * e ≤ tail p h n := tail_loss hp hh hk hu n
  have hscale : scale p n * r ≤ scale p (n+1) := scale_step hp n
  have hmain := mul_le_mul_of_nonneg_right hscale hc
  have hadd := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hscale (show 0 ≤ inflation p by unfold inflation; positivity)).trans
      (scale_inflation hp (n+1))) ha
  change scale p n * d + _ ≤ scale p (n+1) * c + rate p * a + _
  linarith [mul_le_mul_of_nonneg_left hd hs]

theorem carry_bound (hp : 2 ≤ p) (hh : 0 < h) (hk : 2*p ≤ k) (hk' : k < 4*p)
    (n : ℕ) (hg : Good X (width p h k n) ys v)
    (hm : ∀ i ∈ xs, level h (X.height i) ≤ n ∧
      Match p h k (level h (X.height i)) (X.height i)) :
    Good X (block p h) (ys ++ xs) (carry X p h k n xs v) ∧ ∀ t,
      charge X (block p h) (carry X p h k n xs v).groups t + tail p h (n+1) ≤
      scale p (n+1) * charge X (width p h k n) v.groups t + rate p * amount X xs t +
        tail p h 0 := by
  induction n generalizing xs ys v with
  | zero =>
    have hz (i : ι) (hi : i ∈ xs) : Match p h k 0 (X.height i) := by
      obtain ⟨hc,hd⟩ := hm i hi
      exact Nat.eq_zero_of_le_zero hc ▸ hd
    have hh' := one_band hp hh hk (by omega : 0 < k) hk'.le hg hz
    have he : scale p 0 = 1 := by simp [scale,amp]
    dsimp only at hh'
    rw [width_unit p h (by omega),he] at hh'
    rw [carry]
    simpa only [one_mul] using hh'
  | succ n ih =>
    let q := fun i => decide (level h (X.height i) = n+1)
    let now := xs.filter q
    let later := xs.filter (fun i => !q i)
    have hpart : (now ++ later).Perm xs := List.filter_append_perm q xs
    have hw (i : ι) (hi : i ∈ now) : Match p h k (n+1) (X.height i) := by
      obtain ⟨hin,he⟩ := List.mem_filter.mp hi
      rw [← (show level h (X.height i) = n+1 from of_decide_eq_true he)]
      exact (hm i hin).2
    have hl (i : ι) (hi : i ∈ later) :
        level h (X.height i) ≤ n ∧ Match p h k (level h (X.height i)) (X.height i) := by
      obtain ⟨hi',hne⟩ := List.mem_filter.mp hi
      obtain ⟨hj,hij⟩ := hm i hi'
      simp only [q,Bool.not_eq_true',decide_eq_false_iff_not] at hne
      exact ⟨by omega,hij⟩
    obtain ⟨he,hstep⟩ := one_band hp hh hk (by decide : 0 < 2) (by omega) hg hw
    rw [Nat.cast_ofNat,width_double] at he hstep
    obtain ⟨hout,hload⟩ := ih he hl
    have hperm : ((ys ++ now) ++ later).Perm (ys ++ xs) := by
      rw [List.append_assoc]
      exact hpart.append_left _
    rw [carry]
    refine ⟨⟨hout.perm.trans hperm,hout.nonempty,hout.inside⟩,fun t => ?_⟩
    rw [amount_split X hpart]
    change charge X (block p h) (carry X p h k n later
      (lift X (width p h k (n+1)) 2 (accuracy p (n+1)) (join v (sing now)))).groups t + _ ≤ _
    linarith [hload t,hstep t]

end DSA.Box.Sharp
