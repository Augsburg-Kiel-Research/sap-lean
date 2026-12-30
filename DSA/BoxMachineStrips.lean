/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineBatch

@[expose] public section

/-!
# Alternating strips on a multitape machine

The left fold stores the unprocessed input, the orientation bit and
the groups already produced. Clipping slice lengths before converting
them to unary keeps the bound polynomial even for large parameters.
-/

namespace DSA.Machine.Boxing
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def sort (d : Bool) (xs : List Item) := if d then
    xs.mergeSort (fun i j => decide (i.1.1 ≤ j.1.1))
  else xs.mergeSort (fun i j => decide (j.1.2.1 ≤ i.1.2.1))

theorem sort_perm (d : Bool) (xs : List Item) : (sort d xs).Perm xs := by
  rw [sort]
  split <;> exact List.mergeSort_perm _ _

theorem sort_time : ComputableInPolyTime (fun p : Bool × List Item => sort p.1 p.2)
    (encProd encBool (encList itemCode)) (encList itemCode) := by
  unfold sort
  apply ComputableInPolyTime.ite (fst _ _)
  · refine mergeSortWithInput (r := fun (_ : Bool × List Item) (i j : Item) => i.1.1 ≤ j.1.1)
      (snd _ _) ?_ (fun _ _ _ _ => le_trans) (fun _ _ _ => le_total _ _)
    unfold encCapturedComparison itemCode rowCode
    fun_prop
  · refine mergeSortWithInput (r := fun (_ : Bool × List Item) (i j : Item) => j.1.2.1 ≤ i.1.2.1)
      (snd _ _) ?_ (fun _ _ _ _ h h' => h'.trans h) (fun _ _ _ => le_total _ _)
    unfold encCapturedComparison itemCode rowCode
    fun_prop

abbrev Strip := Bool × List Item × List (List Item)
abbrev StripInput := BatchData Item
abbrev StripData := (Params × Strip) × Item
def stripCode := encProd encBool (encProd (encList itemCode) (encList (encList itemCode)))
def stripDataCode := encProd (encProd paramsCode stripCode) itemCode

def advance (q : Params) (v : Strip) (_ : Item) : Strip :=
  let ys := sort v.1 v.2.1
  let k := q.1*q.2
  (!v.1,ys.drop k,v.2.2 ++ chunks q.1 q.2 (sort (!v.1) (ys.take k)))

def strips (p : StripInput) := (p.2.foldl (advance p.1) (true,p.2,[])).2.2

theorem advance_time :
    ComputableInPolyTime (fun p : StripData => advance p.1.1 p.1.2 p.2)
      stripDataCode stripCode := by
  have hq : ComputableInPolyTime (fun p : StripData => p.1.1) stripDataCode paramsCode :=
    (fst _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun p : StripData => p.1.2) stripDataCode stripCode :=
    (snd _ _).comp (fst _ _)
  have hs := bool_not.comp hv.fst'
  have hy := sort_time.comp (hv.fst'.prod hv.snd'.fst')
  have hk := binary_mul.comp hq
  have hz := sort_time.comp (hs.prod (take_time hy hk))
  have hg := (chunks_time itemCode).comp (hq.prod hz)
  exact hs.prod ((drop_time hy hk).prod ((listAppend _).comp (hv.snd'.snd'.prod hg)))

def stripInv (p : StripInput) (done : List Item) (v : Strip) :=
  v.2.1.length ≤ p.2.length ∧ (∀ i ∈ v.2.1, i ∈ p.2) ∧
  v.2.2.length ≤ done.length*p.2.length ∧
  ∀ l ∈ v.2.2, l.length ≤ p.2.length ∧ ∀ i ∈ l, i ∈ p.2

theorem stripInv_step (p : StripInput) (done : List Item) (v : Strip) (i : Item)
    (_ : done ++ [i] <+: p.2) (h : stripInv p done v) :
    stripInv p (done ++ [i]) (advance p.1 v i) := by
  let ys := sort v.1 v.2.1
  let k := p.1.1*p.1.2
  let z := sort (!v.1) (ys.take k)
  have hys : ys.length ≤ p.2.length := (sort_perm _ _).length_eq.le.trans h.1
  have hz : z.length ≤ p.2.length :=
    (sort_perm _ _).length_eq.le.trans (by simp; omega)
  have mem (j : Item) (hj : j ∈ ys) : j ∈ p.2 := h.2.1 j ((sort_perm _ _).mem_iff.mp hj)
  have hc := chunks_size p.1.1 p.1.2 z
  change stripInv _ _ (!v.1,ys.drop k,v.2.2 ++ chunks p.1.1 p.1.2 z)
  refine ⟨?_,fun j hj => mem j (List.mem_of_mem_drop hj),?_,?_⟩
  · simp; omega
  · simp only [List.length_append,List.length_singleton,add_mul,one_mul]
    exact Nat.add_le_add h.2.2.1 (hc.1.trans hz)
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact h.2.2.2 _ hl
    obtain ⟨hl,hm⟩ := hc.2 _ hl
    exact ⟨hl.trans hz,fun j hj =>
      mem j (List.mem_of_mem_take ((sort_perm _ _).mem_iff.mp (hm j hj)))⟩

def stripSize (p : StripInput) := (batchCode itemCode p).length

theorem strips_time : ComputableInPolyTime strips (batchCode itemCode)
    (encList (encList itemCode)) := by
  have hq : ComputableInPolyTime (fun p : StripInput => p.1) (batchCode itemCode) paramsCode :=
    fst _ _
  have hx : ComputableInPolyTime (fun p : StripInput => p.2) (batchCode itemCode)
      (encList itemCode) := snd _ _
  have hn : PolyBounded (fun p => (batchCode itemCode p).length) stripSize := PolyBounded.self
  let B := fun p => stripSize p * (2*stripSize p + 1)
  have hb : PolyBounded (fun p => (batchCode itemCode p).length) B :=
    hn.mul (((PolyBounded.const 2).mul hn).add (PolyBounded.const 1))
  have hu := (PolyBounded.const 3).add ((((PolyBounded.const 2).mul hb).add
    (PolyBounded.const 1)).add ((hn.mul hn).mul (((PolyBounded.const 2).mul hb).add
    (PolyBounded.const 1))))
  have h₀ : ComputableInPolyTime (fun p : StripInput => ((true,p.2,[]) : Strip))
      (batchCode itemCode) stripCode := (const true).prod (hx.prod (const []))
  suffices hh : ComputableInPolyTime
      (fun p : StripInput => p.2.foldl (advance p.1) (true,p.2,[]))
      (batchCode itemCode) stripCode from hh.snd'.snd'
  refine (foldlWith_spec (step := advance) hq hx h₀ advance_time stripInv
    (by intro; simp [stripInv]) stripInv_step hu ?_).1
  intro p done v hp h
  have hs : (encList itemCode p.2).length ≤ stripSize p := length_le_encProd_right _ _ _
  have hl := (Cslib.Encoding.length_le_length_encList _ _).trans hs
  have hcost (l : List Item) (h₁ : l.length ≤ p.2.length) (h₂ : ∀ i ∈ l, i ∈ p.2) :
      (encList itemCode l).length ≤ B p :=
    length_encList_le_mul itemCode (h₁.trans hl)
      (fun i hi => (length_le_encList_of_mem _ (h₂ i hi)).trans hs)
  rw [stripCode,length_encProd,encBool_apply,List.length_singleton,length_encProd]
  apply Nat.add_le_add le_rfl
  apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hcost _ h.1 h.2.1)) _)
  exact length_encList_le_mul _ (h.2.2.1.trans (Nat.mul_le_mul (hp.length_le.trans hl) hl))
    (fun l h' => hcost l (h.2.2.2 _ h').1 (h.2.2.2 _ h').2)

end DSA.Machine.Boxing
