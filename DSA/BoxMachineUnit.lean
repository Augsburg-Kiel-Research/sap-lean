/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineHoles
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

@[expose] public section

/-!
# Polynomial-time unit boxing

The row numbers are unary. Their sum bounds the number of row bands
to visit. The grouping parameters b and s remain binary throughout.
-/

namespace DSA.Machine.Boxing
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def piece (b : ℕ) (xs : List Entry) (i : ℕ) :=
  Holes.split ((xs.filter (fun e => decide (e.2 / b = i))).map Prod.fst)

def bands (b : ℕ) (xs : List Entry) (n : ℕ) := (List.range n).reverse.flatMap (piece b xs)

def auxiliary (b : ℕ) (xs : List Entry) := bands b xs ((xs.map Prod.snd).sum+1)

def unit (p : StripInput) :=
  let v := Outer.assign p
  auxiliary p.1.1 v.1 ++ v.2

def rowsCode := encProd encNat (encList entryCode)
def boxesCode := encList (encList itemCode)

theorem piece_time :
    ComputableInPolyTime (fun p : (ℕ × List Entry) × ℕ => piece p.1.1 p.1.2 p.2)
      (encProd rowsCode encUnary) boxesCode := by
  have he : ComputableInPolyTime (fun p : (ℕ × ℕ) × Entry => decide (p.2.2 / p.1.1 = p.1.2))
      (encProd (encProd encNat encUnary) entryCode) encBool := by
    have h := fst (encProd encNat encUnary) entryCode
    have u := snd (encProd encNat encUnary) entryCode
    exact decide_eq' (binary_div.comp ((unary_to_binary.comp u.snd').prod h.fst'))
      (unary_to_binary.comp h.snd')
  have hp := fst rowsCode encUnary
  have hf := filterWith he (hp.fst'.prod (snd _ _)) hp.snd'
  exact Holes.split_time.comp ((ComputableInPolyTime.map (fst itemCode encUnary)).comp hf)

theorem auxiliary_time :
    ComputableInPolyTime (fun p : ℕ × List Entry => auxiliary p.1 p.2) rowsCode boxesCode := by
  have hs := unary_sum.comp ((ComputableInPolyTime.map (snd itemCode encUnary)).comp
    (snd encNat (encList entryCode)))
  exact flatMapWith piece_time id' ((listReverse _).comp (range.comp (unary_succ.comp hs)))

theorem unit_time : ComputableInPolyTime unit (batchCode itemCode) boxesCode := by
  have hb := (fst paramsCode (encList itemCode)).fst'
  have hu := Outer.assign_time
  exact (listAppend _).comp ((auxiliary_time.comp (hb.prod hu.fst')).prod hu.snd')

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) (c : ι → ℕ) (b : ℕ)

def table (xs : List ι) := xs.map fun i => (item X tag i,c i)

theorem piece_spec (xs : List ι) (n : ℕ) :
    let top := xs.filter (fun i => decide (c i / b = n))
    piece b (table X tag c xs) n =
      (Box.Algorithm.pieces X top.length top).map (List.map (item X tag)) := by
  dsimp only [piece,table]
  rw [List.filter_map,List.map_map]
  exact Holes.split_spec X tag _

theorem bands_spec (n : ℕ) (xs : List ι) :
    bands b (table X tag c xs) n =
      (Box.Algorithm.bands X b c n xs).map (List.map (item X tag)) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    let p := fun i => decide (c i / b = n)
    let rest := xs.filter (fun i => !p i)
    have he : bands b (table X tag c xs) n = bands b (table X tag c rest) n := by
      apply List.flatMap_congr
      intro i hi
      have hlt : i < n := List.mem_range.mp (List.mem_reverse.mp hi)
      have hh : rest.filter (fun j => decide (c j / b = i)) =
          xs.filter (fun j => decide (c j / b = i)) := by
        rw [show rest = _ from rfl, List.filter_filter]
        apply List.filter_congr
        intro j _
        by_cases hj : c j / b = i
        · simp [p,hj,hlt.ne]
        · simp [hj]
      rw [piece_spec,piece_spec]
      rw [hh]
    rw [bands,List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.flatMap_cons,Box.Algorithm.bands,List.map_append,piece_spec]
    exact congrArg (_ ++ ·) (he.trans (ih rest))

theorem auxiliary_spec (xs : List ι) :
    auxiliary b (table X tag c xs) =
      (Box.Algorithm.auxiliary X b xs c).map (List.map (item X tag)) := by
  rw [auxiliary,bands_spec]
  have h : (table X tag c xs).map Prod.snd = xs.map c := by rw [table,List.map_map]; rfl
  rw [h]
  rfl

theorem unit_spec [DecidableEq ι] (hb : 0 < b) {s : ℕ} (hs : 0 < s) (xs : List ι) :
    unit ((b,s),xs.map (item X tag)) =
      (Box.Algorithm.unit X b s xs).map (List.map (item X tag)) := by
  unfold unit Box.Algorithm.unit
  dsimp only
  rw [Outer.assign_spec tag X hb hs,List.map_append]
  exact congrArg (· ++ _) (auxiliary_spec X tag _ _ _)

end DSA.Machine.Boxing
