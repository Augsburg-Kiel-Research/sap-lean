/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeCandidates
public import SAP.QuantitativeTimeFrameStep

@[expose] public section

/-! Reinstating compatible candidates while unwinding the stack. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open LocalRatio Windows
attribute [local instance 2100] Finset.decidableDforallFinset

set_option synthInstance.maxSize 512
open SAP.Runtime.Low.Frame
variable {q : ∀ x, Frame (D x)}
variable {i j : ∀ x, Choice (D x)} {s : ∀ x, Finset (Choice (D x))}
open Turing.MultiTapeTM

theorem Frame.restore_subset {F : Source} (l : List (Choice F)) :
    Frame.restore l ∅ ⊆ l.toFinset := by
  induction l using List.reverseRecOn with
  | nil => simp [Frame.restore]
  | append_singleton l i ih =>
    rw [Frame.restore,List.foldl_append,List.toFinset_append,show [i].toFinset = {i} by simp]
    have hk : Frame.restore l ∅ ⊆ l.toFinset ∪ {i} := ih.trans subset_union_left
    change (family F).restore i (Frame.restore l ∅) ⊆ _
    unfold Candidates.restore
    split
    · exact insert_subset (by simp) hk
    · exact hk

theorem restore_list {l : ∀ x, List (Choice (D x))}
    (h : Scan e l (fun x => mark (D x))) :
    Choices e D (fun x => Frame.restore (l x) ∅) := by
  let t := fun x (u : List (Choice (D x))) => pack (mark (D x)) (Frame.restore u ∅)
  let c := stepInput l e (fun x => mark (D x)) t
  have hh : Choices c (fun u => D u.w) (fun u => Frame.restore u.seen ∅) :=
    (Runs.input c).fst.snd
  have hi : HasChoice c (fun u => D u.w) (fun u => u.item) := (Runs.input c).snd
  refine Scan.fold h t ?_ ?_ ((Scan.count h).bound.mul
    (((PolyBounded.const 2).mul h.size).add (.const 1))) ?_
  · exact HasSet.empty
  · apply (hh.restore hi).congr
    intro x
    simp [t,Frame.restore]
  intro x u hu
  have hs := Frame.restore_subset u
  change bits ((ordered _ _).map _) ≤ _
  refine bits_map (by
    rw [ordered_length]
    exact (card_le_card hs).trans ((List.toFinset_card_le _).trans hu.length_le)) ?_
  intro i hi
  exact bits_mem (List.mem_map_of_mem (hu.subset
    (List.mem_toFinset.mp (hs ((mem_ordered _ _ _).mp hi)))))

end Low

end SAP.Runtime
