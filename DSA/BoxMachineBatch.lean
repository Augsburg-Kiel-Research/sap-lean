/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineMarks

@[expose] public section

/-!
# Batching strips in polynomial bit time

The sizes b and s are encoded in binary. The number of batches to visit
is clipped at the list length, as are both offsets used for slicing.
-/

namespace DSA.Machine.Boxing
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α β : Type} {enc : α ↪ Tape} {input : β ↪ Tape} {xs : β → List α} {n : β → ℕ}

theorem take_time (hl : ComputableInPolyTime xs input (encList enc))
    (hn : ComputableInPolyTime n input encNat) :
    ComputableInPolyTime (fun x => (xs x).take (n x)) input (encList enc) := by
  apply (listTakeWithInput hl (binary_min_unary.comp (((length enc).comp hl).prod hn))).of_enc_eq
  intro x
  simp only [Function.comp_apply]
  rcases le_total (xs x).length (n x) with h | h
  · rw [min_eq_left h,List.take_of_length_le h,List.take_length]
  · rw [min_eq_right h]

theorem drop_time (hl : ComputableInPolyTime xs input (encList enc))
    (hn : ComputableInPolyTime n input encNat) :
    ComputableInPolyTime (fun x => (xs x).drop (n x)) input (encList enc) := by
  apply (listDropWithInput hl (binary_min_unary.comp (((length enc).comp hl).prod hn))).of_enc_eq
  intro x
  simp only [Function.comp_apply]
  rcases le_total (xs x).length (n x) with h | h
  · rw [min_eq_left h,List.drop_eq_nil_of_le h,List.drop_length]
  · rw [min_eq_right h]

def chunk (b i : ℕ) (l : List α) := (l.drop (b*i)).take b

def chunks (b s : ℕ) (l : List α) :=
  ((List.range (min l.length s)).map (fun i => chunk b i l)).filter fun g => !g.isEmpty

theorem batches_eq {b : ℕ} (hb : 0 < b) (s : ℕ) (l : List α) :
    Box.batches b s l =
      ((List.range s).map (fun i => chunk b i l)).filter fun g => !g.isEmpty := by
  induction s generalizing l with
  | zero => simp [Box.batches]
  | succ s ih =>
    rw [Box.batches,List.range_succ_eq_map,List.map_cons,List.map_map,List.filter_cons]
    have he : (fun i => chunk b i l) ∘ Nat.succ = fun i => chunk b i (l.drop b) := by
      funext i
      rw [Function.comp_apply,chunk,chunk,List.drop_drop,Nat.mul_succ,Nat.add_comm]
    rw [he,← ih]
    cases l with
    | nil =>
      have hn : Box.batches b s ([] : List α) = [] := by cases s <;> simp [Box.batches]
      simp [hn,chunk]
    | cons i l =>
      have ht : ((i::l).take b).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (fun h => (List.take_eq_nil_iff.mp h).elim
          (Nat.ne_of_gt hb) (List.cons_ne_nil _ _))
      simp [chunk,ht]

theorem batches_cap {b : ℕ} (hb : 0 < b) {k s : ℕ} (l : List α)
    (hl : l.length ≤ k) (hs : k ≤ s) : Box.batches b k l = Box.batches b s l := by
  induction k generalizing s l with
  | zero =>
    have he : l = [] := by simpa using hl
    cases s <;> simp [he,Box.batches]
  | succ k ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [Box.batches,Box.batches,ih (l.drop b) (s := s) (by simp; omega) (by omega)]

theorem chunks_eq {b : ℕ} (hb : 0 < b) (s : ℕ) (l : List α) :
    chunks b s l = Box.batches b s l := by
  rw [chunks,← batches_eq hb]
  rcases le_total l.length s with h | h
  · rw [min_eq_left h]
    exact batches_cap hb l le_rfl h
  · rw [min_eq_right h]

abbrev Params := ℕ × ℕ
abbrev BatchData (α : Type) := Params × List α
def paramsCode := encProd encNat encNat
def batchCode (enc : α ↪ Tape) := encProd paramsCode (encList enc)

theorem chunks_time (enc : α ↪ Tape) :
    ComputableInPolyTime (fun p : BatchData α => chunks p.1.1 p.1.2 p.2)
      (batchCode enc) (encList (encList enc)) := by
  have hh : ComputableInPolyTime (fun p : BatchData α => p.2)
      (batchCode enc) (encList enc) := snd _ _
  have hs : ComputableInPolyTime (fun p : BatchData α => p.1.2)
      (batchCode enc) encNat := (snd _ _).comp (fst _ _)
  have hc : ComputableInPolyTime (fun p : BatchData α × ℕ => chunk p.1.1.1 p.2 p.1.2)
      (encProd (batchCode enc) encUnary) (encList enc) := by
    have hb := ((fst encNat encNat).comp (fst paramsCode (encList enc))).comp
      (fst (batchCode enc) encUnary)
    exact take_time (drop_time (hh.comp (fst _ _))
      (binary_mul.comp (hb.prod (unary_to_binary.comp (snd _ _))))) hb
  have hr := range.comp (binary_min_unary.comp (((length enc).comp hh).prod hs))
  exact (filter (bool_not.comp (listIsEmpty (encA := enc)))).comp (mapWith hc id' hr)

theorem chunks_size (b s : ℕ) (l : List α) :
    (chunks b s l).length ≤ l.length ∧ ∀ g ∈ chunks b s l,
      g.length ≤ l.length ∧ ∀ i ∈ g, i ∈ l := by
  constructor
  · apply (List.length_filter_le _ _).trans
    simp
  · intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hg).1
    exact ⟨by simp [chunk],fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)⟩

end DSA.Machine.Boxing
