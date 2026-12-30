/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxHeights

@[expose] public section

/-!
# Pair carries for one denominator

The induction has an extra input consisting of boxes arriving from smaller
heights. These boxes are already rounded, so their cost is charged without
the inflation reserved for first-time requests.
-/

namespace DSA.Box

variable {ι : Type} (X : Instance ι)

/-- Actual load with the multiplicities of the given list. -/
def amount (xs : List ι) (t : ℚ) : ℚ :=
  (xs.map (fun i => if X.Active i t then X.height i else 0)).sum

theorem amount_nonneg (xs : List ι) (t : ℚ) : 0 ≤ amount X xs t := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  split
  · exact (X.pos i).le
  · exact le_rfl

theorem amount_split {xs ys zs : List ι} (hp : (ys ++ zs).Perm xs) (t : ℚ) :
    amount X xs t = amount X ys t + amount X zs t := by
  unfold amount
  rw [← (hp.map _).sum_eq, List.map_append, List.sum_append]

theorem charge_nonneg {u : ℚ} (hu : 0 ≤ u) (gs : List (List ι)) (t : ℚ) :
    0 ≤ charge X u gs t := mul_nonneg hu (Nat.cast_nonneg _)

def singles (xs : List ι) := xs.map fun i => [i]

variable {X} {p k n : ℕ} {h : ℚ} {xs ys : List ι} {gs : List (List ι)}

theorem singleton_cover (hm : ∀ i ∈ xs, Match p h k n (X.height i)) :
    Cover X (width p h k n) xs (singles xs) ∧
    ∀ t, charge X (width p h k n) (singles xs) t ≤ inflation p * amount X xs t := by
  constructor
  · constructor
    · have hfl : (singles xs).flatten = xs := by
        clear hm
        induction xs with
        | nil => rfl
        | cons i l ih => simp [singles] at ih ⊢; exact ih
      rw [hfl]
    · intro l hl
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
      refine ⟨by simp,fun _ => 0,⟨by simp,?_,?_⟩⟩
      · simpa using (hm i hi).1
      · simp
  · intro t
    induction xs with
    | nil => simp [singles, charge, amount]
    | cons i l ih =>
      have hround := (hm i (by simp)).2
      have ih' := ih (fun j hj => hm j (List.mem_cons_of_mem _ hj))
      have he : singles (i :: l) = [[i]] ++ singles l := rfl
      rw [he,charge_append]
      have hsingle : charge X (width p h k n) [[i]] t ≤
          inflation p * (if X.Active i t then X.height i else 0) := by
        by_cases ha : X.Active i t
        · have hh := hull_contains X (xs := [i]) (by simp) ha
          simpa [charge,units,hh,ha] using hround
        · have hh : hull X t [i] ≠ true := by simpa [hull_iff,Instance.Active] using ha
          simp [charge,units,hh,ha]
      simpa only [amount,List.map_cons,List.sum_cons,mul_add] using add_le_add hsingle ih'

theorem add_singles (hg : Cover X (width p h k n) xs gs)
    (hm : ∀ i ∈ ys, Match p h k n (X.height i)) :
    Cover X (width p h k n) (xs ++ ys) (gs ++ singles ys) ∧
    ∀ t, charge X (width p h k n) (gs ++ singles ys) t ≤
      charge X (width p h k n) gs t + inflation p * amount X ys t := by
  obtain ⟨hc,hl⟩ := singleton_cover hm
  refine ⟨hg.join hc (List.Perm.refl _),fun t => ?_⟩
  rw [charge_append]
  exact add_le_add_right (hl t) _

/-- Adding the untouched requests to both sides pays only the larger
multiplier. The additive price is taken from the difference of two tails. -/
theorem step_bound {b : ℕ} (hp : 8 ≤ p) (hh : 0 < h) (hk : 2*p ≤ k)
    (hb : 0 < b) (hbp : b ≤ 4*p) (j : ℕ) {a d e w : ℚ}
    (hd : d ≤ a) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (he : e ≤ (1 + 2 / (accuracy p j : ℚ)) * d + loss b (accuracy p j) * width p h k j) :
    amp p j * (e+w) + slack p h (j+1) ≤
      amp p (j+1) * (a+w) + slack p h j := by
  let r := 1 + 2 / (accuracy p j : ℚ)
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have h₁ : e + w ≤ r * (a+w) + loss b (accuracy p j) * width p h k j := by
    have h₁ := mul_le_mul_of_nonneg_left hd (zero_le_one.trans hr)
    have h₂ := le_mul_of_one_le_left hw hr
    change e ≤ r * d + _ at he
    linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans (amp_ge p j))
  have h₃ : amp p j * r * (a+w) ≤ amp p (j+1) * (a+w) :=
    mul_le_mul_of_nonneg_right (amp_step hp j) (add_nonneg ha hw)
  linarith [slack_loss hp hh hk hb hbp j]

theorem column_aux (hp : 8 ≤ p) (hh : 0 < h) (hk : 2*p ≤ k) (hk' : k < 4*p)
    (n : ℕ) (hg : Cover X (width p h k n) ys gs)
    (hm : ∀ i ∈ xs, ∃ j ≤ n, Match p h k j (X.height i)) :
    ∃ out, Cover X (block p h) (ys ++ xs) out ∧ ∀ t,
      charge X (block p h) out t + slack p h (n+1) ≤
      amp p (n+1) * (charge X (width p h k n) gs t + inflation p * amount X xs t) +
        slack p h 0 := by
  classical
  have hp0 : 0 < p := by omega
  have hk0 : 0 < k := by omega
  have hr : 0 ≤ inflation p := by unfold inflation; positivity
  induction n generalizing xs ys gs with
  | zero =>
    have hz (i : ι) (hi : i ∈ xs) : Match p h k 0 (X.height i) := by
      obtain ⟨j,hj,hij⟩ := hm i hi
      have : j = 0 := by omega
      exact this ▸ hij
    obtain ⟨ha,hadd⟩ := add_singles hg hz
    obtain ⟨out,hout,hload⟩ := ha.raise (width_pos hp0 hh hk0 0) hk0 (accuracy_pos hp0 0)
    rw [width_unit p h hk0] at hout hload
    refine ⟨out,hout,fun t => ?_⟩
    have hu := charge_nonneg X (width_pos hp0 hh hk0 0).le gs t
    have hv := mul_nonneg hr (amount_nonneg X xs t)
    have hstep := step_bound hp hh hk hk0 hk'.le 0 (hadd t) (add_nonneg hu hv)
      (w := 0) le_rfl (hload t)
    have h₀ : amp p 0 = 1 := by simp [amp]
    simpa only [h₀,add_zero,one_mul] using hstep
  | succ n ih =>
    let q := fun i => decide (Match p h k (n+1) (X.height i))
    let now := xs.filter q
    let later := xs.filter (fun i => !q i)
    have hpart : (now ++ later).Perm xs := List.filter_append_perm q xs
    have hnow (i : ι) (hi : i ∈ now) : Match p h k (n+1) (X.height i) :=
      of_decide_eq_true (List.mem_filter.mp hi).2
    have hlater (i : ι) (hi : i ∈ later) : ∃ j ≤ n, Match p h k j (X.height i) := by
      obtain ⟨hi',hne⟩ := List.mem_filter.mp hi
      obtain ⟨j,hj,hij⟩ := hm i hi'
      have hlt : j ≠ n+1 := by
        intro he
        subst j
        simp [q,hij] at hne
      exact ⟨j,by omega,hij⟩
    obtain ⟨ha,hadd⟩ := add_singles hg hnow
    have hw := width_pos hp0 hh hk0 (n+1)
    obtain ⟨carry,hc,hl⟩ := ha.raise hw (show 0 < 2 by omega) (accuracy_pos hp0 (n+1))
    rw [Nat.cast_ofNat,width_double] at hc hl
    obtain ⟨out,hout,hload⟩ := ih hc hlater
    have he : ((ys ++ now) ++ later).Perm (ys ++ xs) := by
      rw [List.append_assoc]
      exact hpart.append_left _
    refine ⟨out,⟨hout.perm.trans he,hout.packed⟩,fun t => ?_⟩
    have hu := charge_nonneg X hw.le gs t
    have hv := mul_nonneg hr (amount_nonneg X now t)
    have hstep := step_bound hp hh hk (show 0 < 2 by omega) (by omega) (n+1)
      (hadd t) (add_nonneg hu hv) (mul_nonneg hr (amount_nonneg X later t)) (hl t)
    rw [amount_split X hpart]
    linarith [hload t]

/-- Every input in a single denominator class can be merged to the common
box height. There is no assumption on the number of occupied bands. -/
theorem column (hp : 8 ≤ p) (hh : 0 < h) (hk : 2*p ≤ k) (hk' : k < 4*p)
    (hm : ∀ i ∈ xs, ∃ j, Match p h k j (X.height i)) :
    ∃ out, Cover X (block p h) xs out ∧ ∀ t,
      charge X (block p h) out t ≤
      (1 + 10 / (p : ℚ)) * amount X xs t + slack p h 0 := by
  have hm' : ∃ n, ∀ i ∈ xs, ∃ j ≤ n, Match p h k j (X.height i) := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons i l ih =>
      obtain ⟨j,hj⟩ := hm i (by simp)
      obtain ⟨n,hn⟩ := ih (fun a ha => hm a (List.mem_cons_of_mem _ ha))
      refine ⟨max j n,fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨j,le_max_left _ _,hj⟩
      · obtain ⟨r,hr,hra⟩ := hn a ha
        exact ⟨r,hr.trans (le_max_right _ _),hra⟩
  obtain ⟨n,hn⟩ := hm'
  have hg : Cover X (width p h k n) [] [] := ⟨by simp,by simp⟩
  obtain ⟨out,hout,hload⟩ := column_aux hp hh hk hk' n hg hn
  refine ⟨out,by simpa using hout,fun t => ?_⟩
  have h₁ := hload t
  have hz : charge X (width p h k n) [] t = 0 := by simp [charge]
  rw [hz, zero_add, ← mul_assoc] at h₁
  exact (le_add_of_nonneg_right (slack_nonneg hh.le p (n+1))).trans
    (h₁.trans (add_le_add_left (mul_le_mul_of_nonneg_right (amp_inflation hp _)
      (amount_nonneg X xs t)) _))

end DSA.Box
