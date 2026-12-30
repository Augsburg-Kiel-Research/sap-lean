/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxUnit
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Composition of equal-height boxes

A group is labeled by its member list. A second application of boxing
acts on temporal hulls. Flattening the nested lists preserves the partial
packing and gives the same outer lifetimes, with no second height rounding.
-/

namespace DSA.Box

variable {ι : Type} (X : Instance ι)

/-- The empty-list case merely totalizes the new instance. -/
def endpoints : List ι → ℚ × ℚ
  | [] => (0,1)
  | i :: xs => if xs.isEmpty then (X.start i, X.stop i)
    else (min (X.start i) (endpoints xs).1, max (X.stop i) (endpoints xs).2)

theorem endpoints_valid (xs : List ι) : (endpoints X xs).1 < (endpoints X xs).2 := by
  cases xs with
  | nil => simp [endpoints]
  | cons i xs =>
    rw [endpoints]
    split
    · exact X.valid i
    · exact (min_le_left _ _).trans_lt ((X.valid i).trans_le (le_max_left _ _))

/-- The instance on all possible hulls. Only nonempty labels are used. -/
def onHulls : Instance (List ι) where
  start xs := (endpoints X xs).1
  stop xs := (endpoints X xs).2
  height _ := 1
  valid := endpoints_valid X
  pos _ := zero_lt_one

theorem endpoints_iff {xs : List ι} (h : xs ≠ []) (t : ℚ) :
    ((onHulls X).start xs ≤ t ↔ ∃ i ∈ xs, X.start i ≤ t) ∧
    (t < (onHulls X).stop xs ↔ ∃ i ∈ xs, t < X.stop i) := by
  unfold onHulls
  dsimp only
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    by_cases hn : xs = []
    · simp [hn,endpoints]
    · have he : ¬ xs.isEmpty = true := fun hh => hn (List.isEmpty_iff.mp hh)
      simp only [endpoints, ite_eq_right he, min_le_iff, lt_max_iff, (ih hn).1,
        (ih hn).2, List.mem_cons]
      constructor <;> constructor
      · rintro (ha | ⟨j,hj,hjt⟩)
        · exact ⟨i,Or.inl rfl,ha⟩
        · exact ⟨j,Or.inr hj,hjt⟩
      · rintro ⟨j,(rfl|hj),ha⟩
        · exact Or.inl ha
        · exact Or.inr ⟨j,hj,ha⟩
      · rintro (ha | ⟨j,hj,hjt⟩)
        · exact ⟨i,Or.inl rfl,ha⟩
        · exact ⟨j,Or.inr hj,hjt⟩
      · rintro ⟨j,(rfl|hj),ha⟩
        · exact Or.inl ha
        · exact Or.inr ⟨j,hj,ha⟩

theorem onHulls_active {xs : List ι} (h : xs ≠ []) (t : ℚ) :
    (onHulls X).Active xs t ↔ hull X t xs = true := by
  rw [Instance.Active, (endpoints_iff X h t).1, (endpoints_iff X h t).2, hull_iff]

theorem hull_flatten {ys : List (List ι)} (hn : ∀ l ∈ ys, l ≠ []) (t : ℚ) :
    hull X t ys.flatten = hull (onHulls X) t ys := by
  apply Bool.eq_iff_iff.mpr
  rw [hull_iff, hull_iff]
  apply and_congr
  · constructor
    · rintro ⟨i,hi,ha⟩
      obtain ⟨l,hl,hil⟩ := List.mem_flatten.mp hi
      exact ⟨l,hl,(endpoints_iff _ (hn l hl) t).1.mpr ⟨i,hil,ha⟩⟩
    · rintro ⟨l,hl,ha⟩
      obtain ⟨i,hi,hit⟩ := (endpoints_iff _ (hn l hl) t).1.mp ha
      exact ⟨i,List.mem_flatten.mpr ⟨l,hl,hi⟩,hit⟩
  · constructor
    · rintro ⟨i,hi,ha⟩
      obtain ⟨l,hl,hil⟩ := List.mem_flatten.mp hi
      exact ⟨l,hl,(endpoints_iff _ (hn l hl) t).2.mpr ⟨i,hil,ha⟩⟩
    · rintro ⟨l,hl,ha⟩
      obtain ⟨i,hi,hit⟩ := (endpoints_iff _ (hn l hl) t).2.mp ha
      exact ⟨i,List.mem_flatten.mpr ⟨l,hl,hi⟩,hit⟩

/-- Fixed rational bottoms for every member, with feasibility local to this group. -/
structure Inside (u : ℚ) (xs : List ι) (y : ι → ℚ) : Prop where
  bottom : ∀ i ∈ xs, 0 ≤ y i
  top : ∀ i ∈ xs, y i + X.height i ≤ u
  sep : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → X.Meet i j →
    y i + X.height i ≤ y j ∨ y j + X.height j ≤ y i

def Packed (u : ℚ) (xs : List ι) : Prop := xs ≠ [] ∧ ∃ y, Inside X u xs y

structure Cover (u : ℚ) (xs : List ι) (gs : List (List ι)) : Prop where
  perm : gs.flatten.Perm xs
  packed : ∀ l ∈ gs, Packed X u l

variable {X} {b s : ℕ} {u : ℚ} {xs : List ι} {gs : List (List ι)}

theorem Room.splice (hu : 0 < u) (hp : ∀ l ∈ gs, Packed X u l)
    (h : Room (onHulls X) b gs) : Packed X (b*u) gs.flatten := by
  classical
  obtain ⟨hne,f,hf,hs⟩ := h
  have hn : gs.flatten ≠ [] := by
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil gs hne
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l (hp l hl).1
    exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨l,hl,hi⟩)
  let y := fun l => if h : l ∈ gs then (hp l h).2.choose else (fun _ => 0)
  have hy (l : List ι) (hl : l ∈ gs) : Inside X u l (y l) := by
    simpa [y,hl] using (hp l hl).2.choose_spec
  let box := fun i => if h : i ∈ gs.flatten then (List.mem_flatten.mp h).choose else []
  have hbox (i : ι) (hi : i ∈ gs.flatten) : box i ∈ gs ∧ i ∈ box i := by
    simpa only [box,dite_eq_left hi] using (List.mem_flatten.mp hi).choose_spec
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
  refine ⟨hn,bottom,⟨fun i hi => (mul_nonneg (Nat.cast_nonneg _) hu.le).trans (low i hi),?_,?_⟩⟩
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
        ((onHulls_active X (hp _ (hbox i hi).1).1 t).mpr (hull_contains X (hbox i hi).2 hit))
        ((onHulls_active X (hp _ (hbox j hj).1).1 t).mpr (hull_contains X (hbox j hj).2 hjt))
      exact (lt_or_gt_of_ne (hs _ (hbox i hi).1 _ (hbox j hj).1 he meet)).imp
        (ordered i hi j hj) (ordered j hj i hi)

/-- Pointwise load of a family of height-u boxes. -/
def charge (X : Instance ι) (u : ℚ) (gs : List (List ι)) (t : ℚ) : ℚ :=
  u * units (hull X t) gs

theorem charge_append (X : Instance ι) (u : ℚ) (gs hs : List (List ι)) (t : ℚ) :
    charge X u (gs ++ hs) t = charge X u gs t + charge X u hs t := by
  simp [charge,units_append,mul_add]

theorem Cover.join {ys zs : List ι} {hs : List (List ι)}
    (hg : Cover X u xs gs) (hh : Cover X u ys hs) (hp : (xs ++ ys).Perm zs) :
    Cover X u zs (gs ++ hs) := by
  constructor
  · rw [List.flatten_append]
    exact (hg.perm.append hh.perm).trans hp
  · intro l hl
    exact (List.mem_append.mp hl).elim (hg.packed l) (hh.packed l)

theorem Cover.raise (hg : Cover X u xs gs) (hu : 0 < u) (hb : 0 < b) (hs : 0 < s) :
    ∃ out, Cover X (b*u) xs out ∧ ∀ t,
      charge X (b*u) out t ≤ (1 + 2 / (s : ℚ)) * charge X u gs t + loss b s * u := by
  obtain ⟨boxes,h⟩ := unit_boxes (onHulls X) hb hs gs
  have hn (l : List ι) (hl : l ∈ boxes.flatten) := hg.packed l (h.perm.mem_iff.mp hl)
  refine ⟨boxes.map List.flatten,⟨?_,?_⟩,?_⟩
  · rw [← List.flatten_flatten]
    exact h.perm.flatten.trans hg.perm
  · intro ys hy
    obtain ⟨ls,hls,rfl⟩ := List.mem_map.mp hy
    exact (h.room ls hls).splice hu (fun l hl => hn l (List.mem_flatten.mpr ⟨ls,hls,hl⟩))
  · intro t
    have hu1 : units (active (onHulls X) t) gs = units (hull X t) gs := by
      apply congrArg List.length
      apply List.filter_congr
      intro l hl
      exact Bool.eq_iff_iff.mpr (by simp [active,onHulls_active X (hg.packed l hl).1])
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

end DSA.Box
