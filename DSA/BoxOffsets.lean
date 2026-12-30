/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxUnitRun
public import DSA.BoxSmall

@[expose] public section

/-!
# Internal addresses through successive boxing steps

On each level color the child hulls in their common parent. To retrieve
an address, follow one child per level. Ties from equal lists are settled
by taking the first occurrence.
-/

namespace DSA.Box.Algorithm
open Finset

def first {α : Type} (p : α → Bool) (xs : List α) (d : α) : α := (xs.find? p).getD d

theorem first_spec {α : Type} {p : α → Bool} {xs : List α} (d : α)
    (h : ∃ a ∈ xs, p a = true) : first p xs d ∈ xs ∧ p (first p xs d) = true := by
  unfold first
  cases he : xs.find? p with
  | none =>
    obtain ⟨a,ha,hp⟩ := h
    exact (List.find?_eq_none.mp he a ha hp).elim
  | some a => exact ⟨List.mem_of_find?_eq_some he,List.find?_some he⟩

structure Trays (ι : Type) where
  groups : List (List ι)
  offset : List ι → ι → ℚ

variable {ι : Type} {X : Instance ι} {b s : ℕ} {u : ℚ} {xs ys zs : List ι}
    {gs : List (List ι)} {v w : Trays ι}

structure Good (X : Instance ι) (u : ℚ) (xs : List ι) (v : Trays ι) : Prop where
  perm : v.groups.flatten.Perm xs
  nonempty : ∀ l ∈ v.groups, l ≠ []
  inside : ∀ l ∈ v.groups, Inside X u l (v.offset l)

theorem Good.cover (h : Good X u xs v) : Cover X u xs v.groups :=
  ⟨h.perm,fun l hl => ⟨h.nonempty l hl,_,h.inside l hl⟩⟩

variable [DecidableEq ι]

def join (v w : Trays ι) : Trays ι where
  groups := v.groups ++ w.groups
  offset l := if l ∈ v.groups then v.offset l else w.offset l

theorem Good.join (h : Good X u xs v) (h' : Good X u ys w) (hp : (xs ++ ys).Perm zs) :
    Good X u zs (Algorithm.join v w) := by
  have hh := h.cover.join h'.cover hp
  refine ⟨hh.perm,fun l hl => (hh.packed l hl).1,?_⟩
  intro l hl
  change Inside X u l (if l ∈ v.groups then v.offset l else w.offset l)
  split
  · exact h.inside _ (by assumption)
  · exact h'.inside _ ((List.mem_append.mp hl).resolve_left (by assumption))

theorem room_peak (h : Room X b xs) (t : ℚ) : (here X xs.toFinset t).card ≤ b := by
  obtain ⟨_,f,hb,hs⟩ := h
  rw [← card_range b]
  apply card_le_card_of_injOn f
  · exact fun i hi => mem_range.mpr (hb _ (List.mem_toFinset.mp (mem_filter.mp hi).1))
  · intro i hi j hj he
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    obtain ⟨hj,hb⟩ := mem_filter.mp hj
    exact by_contra (fun hn => hs i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) hn
      (X.meet_of_active ha hb) he)

def splice (X : Instance ι) (u : ℚ) (gs : List (List ι)) (y : List ι → ι → ℚ) :=
  let f := color (onHulls X) ∅ gs
  fun i =>
    let l := first (fun g => decide (i ∈ g)) gs []
    (f l : ℚ)*u + y l i

theorem splice_spec (hu : 0 < u) (hn : ∀ l ∈ gs, l ≠ []) {y : List ι → ι → ℚ}
    (hy : ∀ l ∈ gs, Inside X u l (y l)) (h : Room (onHulls X) b gs) :
    Inside X (b*u) gs.flatten (splice X u gs y) := by
  let f := color (onHulls X) ∅ gs
  let box := fun i : ι => first (fun g => decide (i ∈ g)) gs []
  have hf' := color_spec ∅ (room_peak h)
  have hf (l : List ι) (hl : l ∈ gs) : f l < b :=
    by simpa [f] using hf'.bound l (List.mem_toFinset.mpr hl)
  have hs (l : List ι) (hl : l ∈ gs) (m : List ι) (hm : m ∈ gs) :=
    hf'.sep l (List.mem_toFinset.mpr hl) m (List.mem_toFinset.mpr hm)
  have hbox (i : ι) (hi : i ∈ gs.flatten) : box i ∈ gs ∧ i ∈ box i := by
    obtain ⟨l,hl,hil⟩ := List.mem_flatten.mp hi
    have hh := first_spec (xs := gs) (p := fun g => decide (i ∈ g)) [] ⟨l,hl,decide_eq_true hil⟩
    exact ⟨hh.1,of_decide_eq_true hh.2⟩
  let bottom := fun i => (f (box i) : ℚ)*u + y (box i) i
  have low (i : ι) (hi : i ∈ gs.flatten) : (f (box i) : ℚ)*u ≤ bottom i :=
    le_add_of_nonneg_right ((hy _ (hbox i hi).1).bottom i (hbox i hi).2)
  have high (i : ι) (hi : i ∈ gs.flatten) :
      bottom i + X.height i ≤ ((f (box i) : ℚ) + 1)*u := by
    rw [add_mul,one_mul]
    unfold bottom
    rw [add_assoc]
    exact add_le_add_right ((hy _ (hbox i hi).1).top i (hbox i hi).2) _
  have ordered (i : ι) (hi : i ∈ gs.flatten) (j : ι) (hj : j ∈ gs.flatten)
      (hlt : f (box i) < f (box j)) : bottom i + X.height i ≤ bottom j :=
    (high i hi).trans ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hlt) hu.le).trans (low j hj))
  change Inside X (b*u) gs.flatten bottom
  refine ⟨fun i hi => (mul_nonneg (Nat.cast_nonneg _) hu.le).trans (low i hi),?_,?_⟩
  · intro i hi
    exact (high i hi).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt (hf _ (hbox i hi).1)) hu.le)
  · intro i hi j hj hij hm
    by_cases he : box i = box j
    · have hj' : j ∈ box i := he.symm ▸ (hbox j hj).2
      have hsep := (hy _ (hbox i hi).1).sep i (hbox i hi).2 j hj' hij hm
      unfold bottom
      rw [← he,add_assoc,add_assoc]
      exact hsep.imp (fun h => add_le_add_right h _) (fun h => add_le_add_right h _)
    · obtain ⟨t,hit,hjt⟩ := X.meet_iff.mp hm
      have meet := (onHulls X).meet_of_active
        ((onHulls_active X (hn _ (hbox i hi).1) t).mpr (hull_contains X (hbox i hi).2 hit))
        ((onHulls_active X (hn _ (hbox j hj).1) t).mpr (hull_contains X (hbox j hj).2 hjt))
      exact (lt_or_gt_of_ne (hs _ (hbox i hi).1 _ (hbox j hj).1 he meet)).imp
        (ordered i hi j hj) (ordered j hj i hi)

def lift (X : Instance ι) (u : ℚ) (b s : ℕ) (v : Trays ι) : Trays ι :=
  let boxes := unit (onHulls X) b s v.groups
  ⟨boxes.map List.flatten, fun l =>
    splice X u (first (fun ls => decide (ls.flatten = l)) boxes []) v.offset⟩

theorem lift_spec (hg : Good X u xs v) (hu : 0 < u) (hb : 0 < b) (hs : 0 < s) :
    Good X (b*u) xs (lift X u b s v) ∧ ∀ t,
      charge X (b*u) (lift X u b s v).groups t ≤
      (1 + 2 / (s : ℚ)) * charge X u v.groups t + loss b s * u := by
  let boxes := unit (onHulls X) b s v.groups
  let gs := v.groups
  have h : UnitBoxes (onHulls X) b s gs boxes := unit_spec _ hb hs _
  have hn (l : List ι) (hl : l ∈ boxes.flatten) := hg.cover.packed l (h.perm.mem_iff.mp hl)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · change (boxes.map List.flatten).flatten.Perm xs
    rw [← List.flatten_flatten]
    exact h.perm.flatten.trans hg.perm
  · intro ys hy
    obtain ⟨ls,hls,rfl⟩ := List.mem_map.mp hy
    exact ((h.room ls hls).splice hu (fun l hl => hn l (List.mem_flatten.mpr ⟨ls,hls,hl⟩))).1
  · intro ys hy
    obtain ⟨ls,hls,he⟩ := List.mem_map.mp hy
    let sel := first (fun ls => decide (ls.flatten = ys)) boxes []
    have hs' := first_spec (xs := boxes) (p := fun ls => decide (ls.flatten = ys))
      [] ⟨ls,hls,decide_eq_true he⟩
    have hsub (l : List ι) (hl : l ∈ sel) : l ∈ v.groups :=
      h.perm.mem_iff.mp (List.mem_flatten.mpr ⟨sel,hs'.1,hl⟩)
    change Inside X (b*u) ys (splice X u sel v.offset)
    have hsel : sel.flatten = ys := of_decide_eq_true hs'.2
    exact hsel ▸ splice_spec hu (fun l hl => hg.nonempty l (hsub l hl))
      (fun l hl => hg.inside l (hsub l hl)) (h.room sel hs'.1)
  · intro t
    change charge X (b*u) (boxes.map List.flatten) t ≤ (1 + 2 / (s : ℚ)) * charge X u gs t + loss b s * u
    have hu1 : units (active (onHulls X) t) gs = units (hull X t) gs := by
      apply congrArg List.length
      apply List.filter_congr
      intro l hl
      exact Bool.eq_iff_iff.mpr (by simp [active,onHulls_active X (hg.cover.packed l hl).1])
    have hu2 : units (hull X t) (boxes.map List.flatten) = units (hull (onHulls X) t) boxes := by
      rw [units,List.filter_map,List.length_map,units]
      apply congrArg List.length
      apply List.filter_congr
      intro ls hls
      exact hull_flatten X (fun l hl => (hn l (List.mem_flatten.mpr ⟨ls,hls,hl⟩)).1) t
    have hl := h.load t
    rw [committed,hu1,← hu2] at hl
    have hc : (s : ℚ) * (b * (units (hull X t) (boxes.map List.flatten) : ℚ)) ≤
        (s+2 : ℚ) * units (hull X t) gs + s * (loss b s : ℚ) := by exact_mod_cast hl
    have hpos : (0 : ℚ) < s := by exact_mod_cast hs
    rw [charge,charge]
    apply (mul_le_mul_iff_right₀ hpos).mp
    convert mul_le_mul_of_nonneg_right hc hu.le using 1 <;> field_simp

end DSA.Box.Algorithm
