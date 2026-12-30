/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeApprox
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

@[expose] public section

/-! # Reading zero-terminated unary words on the multitape machine -/

namespace SAP.Lower.Tape
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def stops (xs : List Bool) := xs.zipIdx.filter (fun z => !z.1)
def streak (xs : List Bool) (z : Bool × ℕ) := ((xs.take z.2).reverse.takeWhile id).length
def parse (xs : List Bool) := (stops xs).map (streak xs)

theorem parse_time : ComputableInPolyTime parse encBits (encList encUnary) := by
  have hs : ComputableInPolyTime stops (encList encBool) (encList (encProd encBool encUnary)) :=
    filterWithInput (test := fun _ (z : Bool × ℕ) => !z.1) (zipIdx encBool) (by fun_prop)
  have ht : ComputableInPolyTime (fun z : List Bool × Bool × ℕ => streak z.1 z.2)
      (encProd (encList encBool) (encProd encBool encUnary)) encUnary :=
    length_list' (takeWhileWithInput (pred := fun _ => id)
      ((listReverse encBool).comp (listTakeWithInput (fst _ _) (snd _ _).snd')) (snd _ _))
  exact (mapWithInput (f := streak) hs ht).comp (trans_encList_polyTime encBits encBool).1

def word (n : ℕ) := List.replicate n true ++ [false]

theorem stops_append (xs : List Bool) (n : ℕ) :
    stops (xs ++ word n) = stops xs ++ [(false,xs.length+n)] := by
  have he : (((List.replicate n true).zipIdx xs.length).filter fun z => !z.1) = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    rintro ⟨b,i⟩ h
    have := (List.mem_zipIdx h).2.2
    simp [this]
  simp [stops,word,List.zipIdx_append,he]

theorem parse_append (xs : List Bool) (n : ℕ) (h : xs.reverse.takeWhile id = []) :
    parse (xs ++ word n) = parse xs ++ [n] := by
  rw [parse,stops_append,List.map_append,parse]
  congr 1
  · apply List.map_congr_left
    rintro ⟨b,i⟩ hi
    have hu := (List.mem_zipIdx (List.mem_filter.mp hi).1).2.1
    unfold streak
    rw [List.take_append_of_le_length (by dsimp;omega)]
  · have hh : (word n).take n = List.replicate n true := by
      unfold word
      rw [List.take_append_of_le_length (by simp)]
      simp
    simp [streak,List.take_length_add_append,hh,h]

theorem parse_words (ns : List ℕ) : parse (ns.flatMap word) = ns := by
  induction ns using List.reverseRecOn with
  | nil => rfl
  | append_singleton ns n ih =>
    rw [List.flatMap_append,List.flatMap_singleton,parse_append,ih]
    induction ns using List.reverseRecOn with
    | nil => rfl
    | append_singleton ys k _ => simp [word]

end SAP.Lower.Tape
