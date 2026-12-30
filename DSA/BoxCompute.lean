/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxCarry

@[expose] public section

/-!
# Computing a packing for small rational requests

Process occupied denominators only, in order of first appearance. The
number of denominator passes is bounded both by the list length and
by twice the accuracy parameter. The algorithm uses rational arithmetic.
-/

namespace DSA.Box.Algorithm
open Finset

def blank (ι : Type) : Trays ι := ⟨[],fun _ _ => 0⟩

variable {ι : Type} [DecidableEq ι] {X : Instance ι}
    {p k : ℕ} {h : ℚ} {xs : List ι}

def depth (X : Instance ι) (h : ℚ) (xs : List ι) :=
  ((xs.map (fun i => level h (X.height i))).foldr max 0)

def column (X : Instance ι) (p : ℕ) (h : ℚ) (k : ℕ) (xs : List ι) :=
  carry X p h k (depth X h xs) xs (blank ι)

omit [DecidableEq ι] in
theorem level_le {i : ι} (hi : i ∈ xs) : level h (X.height i) ≤ depth X h xs := by
  induction xs with
  | nil => contradiction
  | cons j ys ih =>
    simp only [depth,List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_max_left _ _
    · exact (ih hi).trans (le_max_right _ _)

theorem column_spec (hp : 8 ≤ p) (hh : 0 < h) (hk : 2*p ≤ k) (hk' : k < 4*p)
    (hx : ∀ i ∈ xs, X.height i ≤ h)
    (hm : ∀ i ∈ xs, denominator p h (X.height i) = k) :
    Good X (block p h) xs (column X p h k xs) ∧ ∀ t,
      charge X (block p h) (column X p h k xs).groups t ≤
      (1 + 10 / (p : ℚ)) * amount X xs t + slack p h 0 := by
  let n := depth X h xs
  have hg : Good X (width p h k n) [] (blank ι) := by constructor <;> simp [blank]
  have hw (i : ι) (hi : i ∈ xs) : level h (X.height i) ≤ n ∧
      Match p h k (level h (X.height i)) (X.height i) := by
    refine ⟨level_le hi,?_⟩
    rw [← hm i hi]
    exact (round_spec (by omega) (X.pos i) (hx i hi)).2.2
  obtain ⟨hout,hload⟩ := carry_spec hp hh hk hk' n hg hw
  rw [List.nil_append] at hout
  refine ⟨hout,fun t => ?_⟩
  have h₁ := hload t
  have hz : charge X (width p h k n) (blank ι).groups t = 0 := by simp [charge,blank]
  rw [hz, zero_add, ← mul_assoc] at h₁
  exact (le_add_of_nonneg_right (slack_nonneg hh.le p (n+1))).trans
    (h₁.trans (add_le_add_left (mul_le_mul_of_nonneg_right (amp_inflation hp _)
      (amount_nonneg X xs t)) _))

def columns (X : Instance ι) (p : ℕ) (h : ℚ) : ℕ → List ι → Trays ι
  | 0, _ | _, [] => blank ι
  | n+1, j :: xs =>
    let k := denominator p h (X.height j)
    let q := fun i => decide (denominator p h (X.height i) = k)
    join (column X p h k ((j::xs).filter q))
      (columns X p h n ((j::xs).filter (fun i => !q i)))

theorem columns_spec (hp : 8 ≤ p) (hh : 0 < h) (hx : ∀ i ∈ xs, X.height i ≤ h)
    (n : ℕ) (hn : xs.length ≤ n) (S : Finset ℕ)
    (hs : ∀ i ∈ xs, denominator p h (X.height i) ∈ S) :
    Good X (block p h) xs (columns X p h n xs) ∧ ∀ t,
      charge X (block p h) (columns X p h n xs).groups t ≤
      (1 + 10 / (p : ℚ)) * amount X xs t + S.card * slack p h 0 := by
  have hpos := slack_nonneg hh.le p 0
  have empty (S : Finset ℕ) : Good X (block p h) [] (blank ι) ∧ ∀ t,
      charge X (block p h) (blank ι).groups t ≤
      (1 + 10 / (p : ℚ)) * amount X [] t + S.card * slack p h 0 := by
    refine ⟨by constructor <;> simp [blank],fun t => ?_⟩
    simpa [blank,charge,amount] using mul_nonneg (Nat.cast_nonneg (α := ℚ) S.card) hpos
  induction n generalizing xs S with
  | zero =>
    have he : xs = [] := by simpa using hn
    rw [he,columns]
    exact empty _
  | succ n ih =>
    cases xs with
    | nil => exact empty _
    | cons j xs =>
      let k := denominator p h (X.height j)
      let q := fun i => decide (denominator p h (X.height i) = k)
      let yes := (j::xs).filter q
      let no := (j::xs).filter (fun i => !q i)
      have hk : k ∈ S := hs _ (List.mem_cons_self ..)
      have hlen : no.length ≤ n := by
        have hno : no.length < (j::xs).length := shorter (i := j) (p := q)
          (List.mem_cons_self ..) (by simp [q,k])
        omega
      have hpart : (yes ++ no).Perm (j::xs) := List.filter_append_perm q _
      have hbounds := round_spec (p := p) (by omega) (X.pos j) (hx _ (List.mem_cons_self ..))
      obtain ⟨ha,ha'⟩ := column_spec (xs := yes) hp hh hbounds.1 hbounds.2.1
        (fun i hi => hx i (List.mem_filter.mp hi).1)
        (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
      have hno (i : ι) (hi : i ∈ no) : denominator p h (X.height i) ∈ S.erase k := by
        obtain ⟨hi,hne⟩ := List.mem_filter.mp hi
        simp only [q,Bool.not_eq_true',decide_eq_false_iff_not] at hne
        exact mem_erase.mpr ⟨hne,hs i hi⟩
      obtain ⟨hd,hd'⟩ := ih (fun i hi => hx i (List.mem_filter.mp hi).1) hlen _ hno
      rw [columns]
      refine ⟨ha.join hd hpart,fun t => ?_⟩
      change charge X (block p h) ((column X p h k yes).groups ++ (columns X p h n no).groups) t ≤ _
      rw [charge_append,amount_split X hpart]
      have he : (S.card : ℚ) = (S.erase k).card + 1 := by
        exact_mod_cast (card_erase_add_one hk).symm
      rw [he]
      apply (add_le_add (ha' t) (hd' t)).trans
      exact le_of_eq (by ring)

def pointwise (X : Instance ι) (p : ℕ) (h : ℚ) (xs : List ι) := columns X p h xs.length xs

theorem pointwise_spec (hp : 8 ≤ p) (hh : 0 < h) (hx : ∀ i ∈ xs, X.height i ≤ h) :
    Good X (block p h) xs (pointwise X p h xs) ∧ ∀ t,
      charge X (block p h) (pointwise X p h xs).groups t ≤
      (1 + 10 / (p : ℚ)) * amount X xs t + 10^13 * h * (p : ℚ)^7 := by
  let S := (range (2*p)).image (fun i => 2*p+i)
  have hs (i : ι) (hi : i ∈ xs) : denominator p h (X.height i) ∈ S := by
    obtain ⟨hl,hu,_⟩ := round_spec (p := p) (by omega) (X.pos i) (hx i hi)
    exact mem_image.mpr ⟨denominator p h (X.height i) - 2*p,mem_range.mpr (by omega),
      Nat.add_sub_of_le hl⟩
  obtain ⟨hg,hl⟩ := columns_spec hp hh hx _ le_rfl S hs
  have hc : S.card ≤ 2*p := card_image_le.trans (card_range _).le
  refine ⟨hg,fun t => (hl t).trans (add_le_add_right ?_ _)⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (slack_nonneg hh.le p 0)).trans
    (total_slack p hh.le)

end DSA.Box.Algorithm
