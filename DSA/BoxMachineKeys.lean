/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import DSA.BoxMachineDraw

@[expose] public section

/-!
# Enumerating occupied denominators

Reverse twice around duplicate removal to keep the first occurrence.
Scanning just those keys gives the same order as peeling off the
class of the first remaining job in the list algorithm.
-/

namespace DSA.Machine.Boxing.Layers
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def keys (ks : List ℕ) := ks.reverse.dedup.reverse

def partitionBy {α : Type} (f : α → ℕ) (xs : List α) :=
  (keys (xs.map f)).map (fun k => (k,xs.filter fun i => decide (f i = k)))

theorem dedup_last (l : List ℕ) (k : ℕ) :
    (l ++ [k]).dedup = (l.filter (fun j => !decide (j = k))).dedup ++ [k] := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : x = k
    · simp [h,ih]
    · rw [List.cons_append,List.dedup_cons,List.filter_cons_of_pos (p := fun j => !decide (j = k)) (a := x) (by simp [h]),List.dedup_cons]
      simp only [List.mem_append,List.mem_singleton,h,or_false,List.mem_filter,
        Bool.not_eq_true',decide_eq_false_iff_not,not_false_eq_true,and_true,ih]
      split <;> rfl

theorem keys_cons (k : ℕ) (l : List ℕ) :
    keys (k::l) = k :: keys (l.filter fun j => !decide (j = k)) := by
  simp [keys,List.reverse_cons,dedup_last,List.filter_reverse]

theorem partitionBy_cons {α : Type} (f : α → ℕ) (j : α) (xs : List α) :
    let q := fun i => decide (f i = f j)
    partitionBy f (j::xs) =
      (f j,(j::xs).filter q) :: partitionBy f ((j::xs).filter fun i => !q i) := by
  dsimp only [partitionBy]
  rw [List.map_cons,keys_cons,List.map_cons,List.filter_map]
  apply congrArg (List.cons _)
  have he : ((j::xs).filter fun i => !decide (f i = f j)) =
      xs.filter (fun i => !decide (f i = f j)) := by simp
  rw [he]
  apply List.map_congr_left
  intro k hk
  simp only [keys,List.mem_reverse,List.mem_dedup,List.mem_map] at hk
  obtain ⟨i,hi,rfl⟩ := hk
  have hn : f i ≠ f j := by simpa using (List.mem_filter.mp hi).2
  rw [List.filter_cons_of_neg (p := fun a => decide (f a = f i)) (a := j) (by simp [Ne.symm hn]),
    List.filter_filter]
  apply congrArg (Prod.mk _)
  apply List.filter_congr
  intro a _
  by_cases ha : f a = f i
  · simp [ha,hn]
  · simp [ha]

theorem partitionBy_map {α β : Type} (f : β → ℕ) (g : α → β) (xs : List α) :
    partitionBy f (xs.map g) =
      (partitionBy (f ∘ g) xs).map (fun p => (p.1,p.2.map g)) := by
  simp [partitionBy,List.map_map,List.filter_map,Function.comp_def]

abbrev argCode := encProd encNat encRat
abbrev listCode := encProd argCode (encList itemCode)
abbrev classCode := encProd encNat (encList itemCode)

def codeFor (a : ℕ × ℚ) (i : Item) := Box.Algorithm.denominator a.1 a.2 i.1.2.2

theorem codeFor_time :
    ComputableInPolyTime (fun p : (ℕ × ℚ) × Item => codeFor p.1 p.2)
      (encProd argCode itemCode) encNat :=
  denominator_time.comp ((fst _ _).prod (snd _ _).fst'.snd'.snd')

theorem partition_time :
    ComputableInPolyTime (fun p : (ℕ × ℚ) × List Item => partitionBy (codeFor p.1) p.2)
      listCode (encList classCode) := by
  have hk := mapWith codeFor_time (fst argCode (encList itemCode)) (snd _ _)
  have hd := (listReverse _).comp (dedup ((listReverse _).comp hk))
  have he : ComputableInPolyTime
      (fun p : ((ℕ × ℚ) × ℕ) × Item => decide (codeFor p.1.1 p.2 = p.1.2))
      (encProd (encProd argCode encNat) itemCode) encBool :=
    decide_eq' (codeFor_time.comp ((fst _ _).fst'.prod (snd _ _))) (fst _ _).snd'
  have ht := fst listCode encNat
  have hf := filterWith he (ht.fst'.prod (snd _ _)) ht.snd'
  exact mapWith ((snd _ _).prod hf) id' hd

end DSA.Machine.Boxing.Layers
