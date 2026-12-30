/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsControllersRead

@[expose] public section

/-!
# Feasibility and reward of the explicit sweep

The full path determines a feasible assignment for the selected
large tasks. The sum of the arc rewards counts each label once,
including labels controlling both edges simultaneously.
-/
namespace SAP.Mixed.Controls
open Cells Finset
open Quantitative.Path.Sweep (Here)
open Quantitative.Cutoff (e)

variable {ι K : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m) (C : Controls ι K)
    {s : State K m} {xs : List (Arc K m)} {x : Arc K m} {i j : ι}
    [DecidableEq ι] [DecidableEq K] [Fintype ι]

omit [DecidableEq K] [Fintype ι] in
theorem nonneg (h : C.Good T x) (d : Bool) : 0 ≤ C.free x.2 d := by
  apply le_trans _ (C.allowance T h d)
  have hl : 0 ≤ C.levels x.2 d := by
    unfold levels
    cases he : x.2 d with
    | none => exact C.positive
    | some j => exact (h d j he).2.2.2.2.1
  exact div_nonneg (mul_nonneg Tiny.trial.pos.le hl) (by norm_num)

theorem large (hw : (C.sweep T).walk s xs) (hi : i ∈ (C.explicit xs).tasks) :
    C.radius < X.height i := by
  obtain ⟨x,hx,d,j,hj,rfl⟩ := C.mem_explicit.mp hi
  exact (C.legal T hw hx d j hj).2.2.2.1

theorem limits (hw : (C.sweep T).walk s xs) (hi : i ∈ (C.explicit xs).tasks)
    (hx : x ∈ xs) (ha : Here T i x.1.val) :
    C.free x.2 false ≤ (C.explicit xs).addr i ∧
    (C.explicit xs).addr i + X.height i ≤ X.capacity - C.free x.2 true := by
  obtain ⟨d,j,hj,rfl,he⟩ := C.at_slot T hw hi hx ha
  have hh := (C.legal T hw hx d j hj).2.2.2.2.2.2
  rw [he]
  exact ⟨hh.1,hh.2.1⟩

omit [DecidableEq K] [Fintype ι] [DecidableEq ι] in
theorem point (ht : xs.map Prod.fst = List.finRange m) (t : Fin m) :
    ∃ x ∈ xs, x.1 = t :=
  List.mem_map.mp (ht.symm ▸ List.mem_finRange t : t ∈ xs.map Prod.fst)

theorem valid (hw : (C.sweep T).walk s xs) (ht : xs.map Prod.fst = List.finRange m) :
    X.Valid (C.explicit xs) := by
  have hb (i) (hi : i ∈ (C.explicit xs).tasks) :
      0 ≤ (C.explicit xs).addr i ∧ (C.explicit xs).addr i + X.height i ≤ X.capacity := by
    obtain ⟨x,hx,d,j,hj,rfl⟩ := C.mem_explicit.mp hi
    have hg := C.legal T hw hx
    obtain ⟨hl,hu⟩ := C.limits T hw hi hx (hg d j hj).1
    exact ⟨(C.nonneg T hg false).trans hl,hu.trans (sub_le_self _ (C.nonneg T hg true))⟩
  refine ⟨fun i hi => Rat.cast_nonneg.mpr (hb _ hi).1,?_,?_⟩
  · intro i hi
    rw [← Rat.cast_add]
    exact Rat.cast_le.mpr (hb _ hi).2
  · intro i hi j hj ne hm
    obtain ⟨t,ha,hb⟩ := Levels.simultaneous T hm
    obtain ⟨x,hx,rfl⟩ := point ht t
    obtain ⟨d,k,hk,rfl,he⟩ := C.at_slot T hw hi hx ha
    obtain ⟨b,l,hl,rfl,hf⟩ := C.at_slot T hw hj hx hb
    have hh := (C.legal T hw hx d k hk).2.2.2.2.2.2.2.2 b l hl
    rw [ite_eq_right ne] at hh
    rw [he,hf,← Rat.cast_add,← Rat.cast_add]
    exact hh.imp Rat.cast_le.mpr Rat.cast_le.mpr

def starts (xs : List (Arc K m)) :=
  univ.filter (fun i => ∃ x ∈ xs, i ∈ C.charge T x)

theorem pay (hn : (xs.map Prod.fst).Nodup) :
    (C.sweep T).pay xs = X.value (C.starts T xs) := by
  induction xs with
  | nil => simp [SlotGraph.pay,starts,Instance.value]
  | cons x xs ih =>
    obtain ⟨hh,ht⟩ := List.nodup_cons.mp hn
    have he : C.starts T (x::xs) = C.charge T x ∪ C.starts T xs := by
      ext i
      unfold starts
      simp only [mem_filter,mem_univ,true_and,List.exists_mem_cons_iff,mem_union]
    have hd : Disjoint (C.charge T x) (C.starts T xs) := by
      apply disjoint_left.mpr
      intro i hi hj
      obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hj).2
      have eq := (mem_filter.mp hy').2.2.symm.trans (mem_filter.mp hi).2.2
      exact hh (List.mem_map.mpr ⟨y,hy,Fin.ext eq⟩)
    rw [he,Instance.value,sum_union hd]
    change X.value (C.charge T x) + (C.sweep T).pay xs = _
    rw [ih ht]
    rfl

theorem pay_explicit (hw : (C.sweep T).walk s xs) (ht : xs.map Prod.fst = List.finRange m) :
    (C.sweep T).pay xs = X.value (C.explicit xs).tasks := by
  rw [C.pay T (ht.symm ▸ List.nodup_finRange _)]
  apply congrArg X.value
  ext i
  constructor
  · intro hi
    obtain ⟨x,hx,h⟩ := (mem_filter.mp hi).2
    exact (mem_filter.mpr ⟨mem_univ _,x,hx,(mem_filter.mp h).2.1⟩)
  · intro hi
    let t : Fin m := ⟨T.first i,(T.length i).trans_lt (T.ends _)⟩
    obtain ⟨x,hx,he⟩ := point ht t
    have ha : Here T i x.1.val := by rw [he]; exact ⟨le_rfl,T.length _⟩
    obtain ⟨d,j,hj,h,_⟩ := C.at_slot T hw hi hx ha
    exact mem_filter.mpr ⟨mem_univ _,x,hx,
      mem_filter.mpr ⟨mem_univ _,⟨d,j,hj,h⟩,by rw [he]⟩⟩

end SAP.Mixed.Controls
