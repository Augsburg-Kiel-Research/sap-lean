/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxSharpCarry
public import DSA.BoxPack

@[expose] public section

/-!
# Equal-height boxes with the fourth-power additive loss

The charge at every time is at most the original load multiplied by
1 + O(1/p), plus 4·10¹¹ h p⁴ (1 + ⌊log₂ p⌋). This applies to every
integer p ≥ 2. For p ≥ 8 the multiplier is at most 1 + 10/p.
-/

namespace DSA.Box.Sharp
open Algorithm Finset

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {xs : List ι}
    {p k : ℕ} {h : ℚ}

theorem column_bound (hp : 2 ≤ p) (hh : 0 < h) (hk : 2*p ≤ k) (hk' : k < 4*p)
    (hx : ∀ i ∈ xs, X.height i ≤ h)
    (hm : ∀ i ∈ xs, denominator p h (X.height i) = k) :
    Good X (block p h) xs (Algorithm.column X p h k xs) ∧ ∀ t,
      charge X (block p h) (Algorithm.column X p h k xs).groups t ≤
      rate p * amount X xs t + tail p h 0 := by
  let n := depth X h xs
  have hg : Good X (width p h k n) [] (blank ι) := by constructor <;> simp [blank]
  have hw (i : ι) (hi : i ∈ xs) : level h (X.height i) ≤ n ∧
      Match p h k (level h (X.height i)) (X.height i) := by
    refine ⟨level_le hi,?_⟩
    rw [← hm i hi]
    exact (round_spec (by omega) (X.pos i) (hx i hi)).2.2
  obtain ⟨hout,hload⟩ := carry_bound hp hh hk hk' n hg hw
  rw [List.nil_append] at hout
  refine ⟨hout,fun t => ?_⟩
  have he := hload t
  have hz : charge X (width p h k n) (blank ι).groups t = 0 := by simp [charge,blank]
  rw [hz,mul_zero,zero_add] at he
  exact (le_add_of_nonneg_right (tail_nonneg hh.le p (n+1))).trans he

theorem columns_bound (hp : 2 ≤ p) (hh : 0 < h) (hx : ∀ i ∈ xs, X.height i ≤ h)
    (n : ℕ) (hn : xs.length ≤ n) (S : Finset ℕ)
    (hs : ∀ i ∈ xs, denominator p h (X.height i) ∈ S) :
    Good X (block p h) xs (Algorithm.columns X p h n xs) ∧ ∀ t,
      charge X (block p h) (Algorithm.columns X p h n xs).groups t ≤
      rate p * amount X xs t + S.card * tail p h 0 := by
  have hpos := tail_nonneg hh.le p 0
  have empty (S : Finset ℕ) : Good X (block p h) [] (blank ι) ∧ ∀ t,
      charge X (block p h) (blank ι).groups t ≤
      rate p * amount X [] t + S.card * tail p h 0 := by
    refine ⟨by constructor <;> simp [blank],fun t => ?_⟩
    simpa [blank,charge,amount] using mul_nonneg (Nat.cast_nonneg (α := ℚ) S.card) hpos
  induction n generalizing xs S with
  | zero =>
    have he : xs = [] := by simpa using hn
    rw [he,Algorithm.columns]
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
      obtain ⟨ha,ha'⟩ := column_bound (xs := yes) hp hh hbounds.1 hbounds.2.1
        (fun i hi => hx i (List.mem_filter.mp hi).1)
        (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
      have hno (i : ι) (hi : i ∈ no) : denominator p h (X.height i) ∈ S.erase k := by
        obtain ⟨hi,hne⟩ := List.mem_filter.mp hi
        simp only [q,Bool.not_eq_true',decide_eq_false_iff_not] at hne
        exact mem_erase.mpr ⟨hne,hs i hi⟩
      obtain ⟨hd,hd'⟩ := ih (fun i hi => hx i (List.mem_filter.mp hi).1) hlen _ hno
      rw [Algorithm.columns]
      refine ⟨ha.join hd hpart,fun t => ?_⟩
      change charge X (block p h) ((Algorithm.column X p h k yes).groups ++
        (Algorithm.columns X p h n no).groups) t ≤ _
      rw [charge_append,amount_split X hpart]
      have he : (S.card : ℚ) = (S.erase k).card + 1 := by
        exact_mod_cast (card_erase_add_one hk).symm
      rw [he]
      apply (add_le_add (ha' t) (hd' t)).trans
      exact le_of_eq (by ring)

def error (p : ℕ) (h : ℚ) : ℚ := 4*10^11*h*(p:ℚ)^4*((p.log2:ℚ)+1)

theorem pointwise_bound (hp : 2 ≤ p) (hh : 0 < h) (hx : ∀ i ∈ xs, X.height i ≤ h) :
    Good X (block p h) xs (Algorithm.pointwise X p h xs) ∧ ∀ t,
      charge X (block p h) (Algorithm.pointwise X p h xs).groups t ≤
      rate p * amount X xs t + error p h := by
  let S := (range (2*p)).image (fun i => 2*p+i)
  have hs (i : ι) (hi : i ∈ xs) : denominator p h (X.height i) ∈ S := by
    obtain ⟨hl,hu,_⟩ := round_spec (p := p) (by omega) (X.pos i) (hx i hi)
    exact mem_image.mpr ⟨denominator p h (X.height i) - 2*p,mem_range.mpr (by omega),
      Nat.add_sub_of_le hl⟩
  obtain ⟨hg,hl⟩ := columns_bound hp hh hx _ le_rfl S hs
  have hc : S.card ≤ 2*p := card_image_le.trans (card_range _).le
  refine ⟨hg,fun t => (hl t).trans (add_le_add_right ?_ _)⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (tail_nonneg hh.le p 0)).trans
    (total_tail p hh.le)

def pack (X : Instance ι) (p : ℕ) (h : ℚ) (xs : List ι) :=
  let v := Algorithm.pointwise X p h xs
  splice X (block p h) v.groups v.offset

theorem pack_bound {L : ℚ} (hp : 2 ≤ p) (hh : 0 < h) (hx : ∀ i ∈ xs, X.height i ≤ h)
    (hl : ∀ t, amount X xs t ≤ L) :
    Inside X (rate p * L + error p h) xs (pack X p h xs) := by
  have hp0 : 0 < p := by omega
  have hL := (amount_nonneg X xs 0).trans (hl 0)
  have hr : 0 ≤ rate p := by unfold rate; split <;> positivity
  obtain ⟨hg,hc⟩ := pointwise_bound hp hh hx
  apply Algorithm.place hg (by unfold block; positivity) (by unfold error; positivity)
  exact fun t => (hc t).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hl t) hr) _)

end DSA.Box.Sharp
