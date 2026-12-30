/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsControllersFixed

@[expose] public section

/-!
# Reading a fixed address from a sweep

A controller present at one slot occurs on the same side with the
same data at every slot of the path in its lifetime. If a label has
controllers on both sides, the local checks identify their addresses.
-/
namespace SAP.Mixed.Controls
open Cells Finset
open Quantitative.Path.Sweep (Here)

variable {ι K : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m) (C : Controls ι K)
    {s : State K m} {xs : List (Arc K m)} {x y : Arc K m} {d : Bool} {j : K}
    [DecidableEq ι] [DecidableEq K] [Fintype ι]

theorem continuous (hw : (C.sweep T).walk s xs) (hx : x ∈ xs) (hy : y ∈ xs)
    (hj : j ∈ x.2 d) (ha : Here T (C.label j) y.1.val) : j ∈ y.2 d := by
  induction xs generalizing s x y with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨_,hg,ht⟩ := (C.walk_cons T).mp hw
    rcases List.mem_cons.mp hx with rfl|hxt <;> rcases List.mem_cons.mp hy with rfl|hy
    · exact hj
    · have h₀ : x.1.val+1 ≤ y.1.val := C.times T ht hy
      have hh := (C.right_mem T).mpr (show j ∈ x.2 d ∧ x.1.val < T.last (C.label j) from
        ⟨hj,h₀.trans ha.2⟩)
      cases zs with
      | nil => contradiction
      | cons w ws =>
        rw [← ((C.walk_cons T).mp ht).1] at hh
        exact ih ht List.mem_cons_self hy ((C.left_mem T).mp hh).1 ha
    · cases zs with
      | nil => contradiction
      | cons w ws =>
        have he := ((C.walk_cons T).mp ht).1
        have h₀ : w.1.val = y.1.val+1 := congrArg (fun s => s.1.val) he
        have h₁ : w.1.val ≤ x.1.val := by
          rw [h₀]; exact C.times T ht hxt
        have h₂ : T.first (C.label j) < w.1.val := by rw [h₀]; exact Nat.lt_succ_of_le ha.1
        have hm : j ∈ w.2 d := ih ht hxt List.mem_cons_self hj
          ⟨h₂.le,h₁.trans ((C.legal T ht hxt) d j hj).1.2⟩
        have hh := (C.left_mem T).mpr (And.intro hm h₂)
        rw [he] at hh
        exact ((C.right_mem T).mp hh).1
    · exact ih ht hxt hy hj ha

def labels (xs : List (Arc K m)) : List (Bool × K) :=
  xs.flatMap fun x => [false,true].filterMap fun d => (x.2 d).map (fun j => (d,j))

omit [DecidableEq ι] [DecidableEq K] [Fintype ι] in
theorem mem_labels : (d,j) ∈ labels xs ↔ ∃ x ∈ xs, j ∈ x.2 d := by
  simp only [labels,List.mem_flatMap,List.mem_filterMap,Option.map_eq_some_iff,Prod.mk.injEq,
    Option.mem_def]
  constructor
  · rintro ⟨x,hx,b,_,l,he,rfl,rfl⟩
    exact ⟨x,hx,he⟩
  · rintro ⟨x,hx,hj⟩
    exact ⟨x,hx,d,by cases d <;> simp,j,hj,rfl,rfl⟩

def addr (xs : List (Arc K m)) (i : ι) :=
  ((labels xs).find? fun a => decide (C.label a.2 = i)).elim 0 (fun a => C.address a.1 a.2)

def explicit (xs : List (Arc K m)) : Answer ι :=
  ⟨univ.filter (fun i => ∃ x ∈ xs, C.present x.2 i),C.addr xs⟩

omit [DecidableEq K] in
theorem mem_explicit {i : ι} :
    i ∈ (C.explicit xs).tasks ↔ ∃ x ∈ xs, ∃ d : Bool, ∃ j ∈ x.2 d, C.label j = i := by
  rw [explicit]
  exact mem_filter.trans (and_iff_right (mem_univ _))

omit [DecidableEq K] in
theorem read {i : ι} (hi : i ∈ (C.explicit xs).tasks) :
    ∃ x ∈ xs, ∃ d : Bool, ∃ j ∈ x.2 d, C.label j = i ∧ (C.explicit xs).addr i = C.address d j := by
  obtain ⟨x,hx,d,j,hj,h⟩ := C.mem_explicit.mp hi
  have hm := mem_labels.mpr (show ∃ x ∈ xs, j ∈ x.2 d from ⟨x,hx,hj⟩)
  let p := fun a : Bool × K => decide (C.label a.2 = i)
  cases he : (labels xs).find? p with
  | none => exact False.elim (List.find?_eq_none.mp he _ hm (decide_eq_true h))
  | some a =>
    obtain ⟨b,l⟩ := a
    obtain ⟨y,hy,hl⟩ := mem_labels.mp (List.mem_of_find?_eq_some he)
    have ha := List.find?_some he
    change decide (C.label l = i) = true at ha
    exact ⟨y,hy,b,l,hl,of_decide_eq_true ha,
      by change ((labels xs).find? p).elim 0 _ = _; rw [he]; rfl⟩

theorem at_slot {i : ι} (hw : (C.sweep T).walk s xs) (hi : i ∈ (C.explicit xs).tasks)
    (hx : x ∈ xs) (ha : Here T i x.1.val) :
    ∃ d : Bool, ∃ j ∈ x.2 d, C.label j = i ∧ (C.explicit xs).addr i = C.address d j := by
  obtain ⟨y,hy,d,j,hj,rfl,h⟩ := C.read hi
  exact ⟨d,j,C.continuous T hw hy hx hj ha,rfl,h⟩

theorem read_address (hw : (C.sweep T).walk s xs) (hx : x ∈ xs) (hj : j ∈ x.2 d) :
    (C.explicit xs).addr (C.label j) = C.address d j := by
  have hi := C.mem_explicit.mpr ⟨x,hx,d,j,hj,rfl⟩
  have hg := C.legal T hw hx
  obtain ⟨b,l,hl,he,h⟩ := C.at_slot T hw hi hx (hg d j hj).1
  have hh := (hg b l hl).2.2.2.2.2.2.2.2 d j hj
  rw [ite_eq_left he] at hh
  exact h.trans hh

end SAP.Mixed.Controls
