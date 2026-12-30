/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineColor

@[expose] public section

/-!
# Polynomial-time machine for greedy coloring

A table entry stores an input record and a unary row number. Every update
adds at most one entry and searches only up to the number of records and
forbidden rows already present. These bounds apply to malformed records too.
-/

namespace DSA.Machine.Boxing
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Algorithm

theorem available_time : ComputableInPolyTime available (encList encUnary) encUnary := by
  have h : ComputableInPolyTime (fun p : List ℕ × ℕ => !decide (p.2 ∈ p.1))
      (encProd (encList encUnary) encUnary) encBool :=
    bool_not.comp (decide_mem (fst _ _) (snd _ _))
  exact listHeadDWithInput (filterWith h id' (range.comp (unary_succ.comp (length encUnary)))) (const 0)

theorem present_time : ComputableInPolyTime (fun p : ℚ × Entry => present p.1 p.2)
    (encProd encRat entryCode) encBool := by
  unfold present entryCode itemCode rowCode
  fun_prop

theorem occupied_time : ComputableInPolyTime (fun p : ℚ × List Entry => occupied p.1 p.2)
    (encProd encRat (encList entryCode)) (encList encUnary) :=
  (map (snd itemCode encUnary)).comp (filterWith present_time (fst _ _) (snd _ _))

abbrev UpdateData := (List ℕ × List Entry) × Item
def updateCode := encProd (encProd (encList encUnary) (encList entryCode)) itemCode

theorem update_time :
    ComputableInPolyTime (fun p : UpdateData => update p.1.1 p.1.2 p.2)
      updateCode (encList entryCode) := by
  have hf : ComputableInPolyTime (fun p : UpdateData => p.1.1)
      updateCode (encList encUnary) := (fst _ _).comp (fst _ _)
  have ha : ComputableInPolyTime (fun p : UpdateData => p.1.2)
      updateCode (encList entryCode) := (snd _ _).comp (fst _ _)
  have hi : ComputableInPolyTime (fun p : UpdateData => p.2) updateCode itemCode :=
    snd _ _
  have ht := (fst encRat (encProd encRat encRat)).comp ((fst rowCode encUnary).comp hi)
  have hb := (listAppend encUnary).comp (hf.prod (occupied_time.comp (ht.prod ha)))
  exact (decide_mem ((map (fst itemCode encUnary)).comp ha) hi).ite_decide ha
    ((cons entryCode).comp ((hi.prod (available_time.comp hb)).prod ha))

theorem sorted_time : ComputableInPolyTime sorted (encList itemCode) (encList itemCode) := by
  refine mergeSortWithInput (r := fun (_ : List Item) (i j : Item) => j.1.1 ≤ i.1.1)
    id' ?_ (fun _ _ _ _ h h' => h'.trans h) (fun _ _ _ => le_total _ _)
  unfold encCapturedComparison itemCode rowCode
  fun_prop

def size (p : Input) := (inputCode p).length

theorem source_size (p : Input) :
    p.1.length ≤ size p ∧ p.2.length ≤ size p ∧ ∀ i ∈ p.2, (itemCode i).length ≤ size p := by
  unfold size inputCode
  rw [length_encProd]
  have hf := Cslib.Encoding.length_le_length_encList encUnary p.1
  have hg := Cslib.Encoding.length_le_length_encList itemCode p.2
  exact ⟨by omega,by omega,fun i hi => (length_le_encList_of_mem _ hi).trans (by omega)⟩

def invariant (p : Input) (ys : List Item) (a : List Entry) :=
  a.length ≤ ys.length ∧ ∀ e ∈ a, e.1 ∈ p.2 ∧ e.2 ≤ p.1.length + ys.length

theorem invariant_step (p : Input) (ys : List Item) (a : List Entry) (i : Item)
    (hp : ys ++ [i] <+: (sorted p.2).reverse) (ha : invariant p ys a) :
    invariant p (ys ++ [i]) (update p.1 a i) := by
  have hi : i ∈ p.2 := by
    have hh := hp.subset (show i ∈ ys ++ [i] by simp)
    simpa [sorted] using hh
  have h' (e : Entry) (he : e ∈ a) :
      e.1 ∈ p.2 ∧ e.2 ≤ p.1.length + (ys ++ [i]).length := by
    obtain ⟨hm,hu⟩ := ha.2 e he
    exact ⟨hm,by simp; omega⟩
  have hl := ha.1
  rw [update]
  split
  · exact ⟨by simp; omega,h'⟩
  · refine ⟨by simp; omega,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨hi,?_⟩
      rw [available_eq]
      apply (fresh_le _).trans
      apply (List.toFinset_card_le _).trans
      simp only [occupied,List.length_append,List.length_map,List.length_singleton]
      have := List.length_filter_le (present i.1.1) a
      omega
    · exact h' _ he

theorem invariant_size (p : Input) (ys : List Item) (a : List Entry)
    (hp : ys <+: (sorted p.2).reverse) (ha : invariant p ys a) :
    (encList entryCode a).length ≤ size p * (2*(4*size p+1)+1) := by
  obtain ⟨hf,hg,hi⟩ := source_size p
  have hy : ys.length ≤ p.2.length := by simpa [sorted] using hp.length_le
  apply length_encList_le_mul entryCode (ha.1.trans (hy.trans hg))
  intro e he
  obtain ⟨hm,hu⟩ := ha.2 e he
  have hl := hi _ hm
  rw [entryCode,length_encProd,encUnary_apply,List.length_replicate]
  omega

theorem draw_time : ComputableInPolyTime draw inputCode (encList entryCode) := by
  have hf : ComputableInPolyTime (fun p : Input => p.1) inputCode (encList encUnary) := fst _ _
  have hg := (listReverse _).comp (sorted_time.comp (snd (encList encUnary) _))
  have hs : PolyBounded (fun p => (inputCode p).length) size := PolyBounded.self
  exact (foldlWith_spec (step := update) hf hg (const []) update_time invariant
    (by intro p; simp [invariant]) invariant_step
    (hs.mul (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul hs).add
      (PolyBounded.const 1))).add (PolyBounded.const 1))) invariant_size).1

end DSA.Machine.Boxing
