/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineUnit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup

@[expose] public section

/-!
# Lifting the machine between consecutive height bands

A nonempty group has the earliest start and the latest departure.
The index of its first occurrence tags its hull. Those tags have
length bounded by the number of input groups.
-/

namespace DSA.Machine.Boxing.Layers
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Cells := List (List Item)

def index (xs : Cells) (l : List Item) := (xs.zipIdx.lookup l).getD 0

def lo (l : List Item) :=
  let ts := l.map fun i => i.1.1
  ts.foldl min (ts.headD 0)

def hi (l : List Item) :=
  let ts := l.map fun i => i.1.2.1
  ts.foldl max (ts.headD 1)

def label (xs : Cells) (l : List Item) : Item := ((lo l,hi l,1),index xs l)

def labels (xs : Cells) := xs.map (label xs)

theorem index_time : ComputableInPolyTime (fun p : Cells × List Item => index p.1 p.2)
    (encProd boxesCode (encList itemCode)) encUnary :=
  (listLookup_with ((zipIdx (encList itemCode)).comp (fst _ _)) (snd _ _)).optionGetDWithInput
    (const 0)

theorem lo_time : ComputableInPolyTime lo (encList itemCode) encRat := by
  have ht := ComputableInPolyTime.map (id' (encIn := itemCode)).fst'.fst'
  exact rat_listMinD.comp ((listHeadDWithInput ht (const 0)).prod ht)

theorem hi_time : ComputableInPolyTime hi (encList itemCode) encRat := by
  have ht := ComputableInPolyTime.map (id' (encIn := itemCode)).fst'.snd'.fst'
  exact rat_listMaxD.comp ((listHeadDWithInput ht (const 1)).prod ht)

theorem label_time : ComputableInPolyTime (fun p : Cells × List Item => label p.1 p.2)
    (encProd boxesCode (encList itemCode)) itemCode :=
  ((lo_time.comp (snd _ _)).prod ((hi_time.comp (snd _ _)).prod (const 1))).prod index_time

theorem labels_time : ComputableInPolyTime labels boxesCode (encList itemCode) :=
  mapWith label_time id' id'

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ)

def encode (gs : List (List ι)) : Cells := gs.map (List.map (item X tag))

theorem endpoints (l : List ι) : (lo (l.map (item X tag)),hi (l.map (item X tag))) =
    Box.endpoints X l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases l with
    | nil => simp [lo,hi,item,Box.endpoints]
    | cons j ys =>
      rw [Box.endpoints]
      simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,← ih,lo,hi,List.map_cons,
        List.headD_cons,List.foldl_cons,min_self,max_self,List.foldl_assoc,item]

theorem item_inj : Function.Injective (item X tag) :=
  fun _ _ he => tag.injective (congrArg Prod.snd he)

theorem zip_lookup {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) (ha : a ∈ l) (n : ℕ) :
    (l.zipIdx n).lookup a = some (l.idxOf a + n) := by
  induction l generalizing n with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.zipIdx_cons,List.lookup_cons,List.idxOf_cons]
    by_cases h : a = i
    · simp [h]
    · simp [beq_eq_false_iff_ne.mpr h, Ne.symm h,ih ((List.mem_cons.mp ha).resolve_left h),Nat.add_assoc,Nat.add_comm 1]

variable [DecidableEq ι]

include tag in
theorem tag_exists (gs : List (List ι)) : ∃ t : List ι ↪ ℕ, ∀ l ∈ gs, t l = gs.idxOf l := by
  have : Countable ι := tag.injective.countable
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (List ι)
  let t := fun l => if l ∈ gs then gs.idxOf l else gs.length + f l
  have ht : Function.Injective t := by
    intro l r he
    unfold t at he
    split at he <;> split at he
    · exact (List.idxOf_inj (by assumption : l ∈ gs)).mp he
    · have := List.idxOf_lt_length_iff.mpr (by assumption : l ∈ gs)
      omega
    · have := List.idxOf_lt_length_iff.mpr (by assumption : r ∈ gs)
      omega
    · exact hf (Nat.add_left_cancel he)
  exact ⟨⟨t,ht⟩,fun l hl => ite_eq_left hl⟩

theorem label_eq {gs : List (List ι)} {t : List ι ↪ ℕ} (ht : ∀ l ∈ gs, t l = gs.idxOf l)
    (l : List ι) (hl : l ∈ gs) :
    label (encode X tag gs) (l.map (item X tag)) = item (Box.onHulls X) t l := by
  have he : (encode X tag gs).idxOf (l.map (item X tag)) = gs.idxOf l := by
    have hinj := List.map_injective_iff.mpr (item_inj X tag)
    clear ht hl
    induction gs with
    | nil => rfl
    | cons i gs ih =>
      rw [encode,List.map_cons,List.idxOf_cons,List.idxOf_cons]
      simp only [encode] at ih
      simp only [beq_iff_eq,hinj.eq_iff,ih]
  have hm : l.map (item X tag) ∈ encode X tag gs := List.mem_map_of_mem hl
  have hs := endpoints X tag l
  rw [label,index,zip_lookup _ _ hm 0,he,Nat.add_zero,Option.getD_some,← ht _ hl]
  rw [show lo (l.map (item X tag)) = _ from congrArg Prod.fst hs,
    show hi (l.map (item X tag)) = _ from congrArg Prod.snd hs]
  rfl

theorem labels_eq {gs : List (List ι)} {t : List ι ↪ ℕ} (ht : ∀ l ∈ gs, t l = gs.idxOf l) :
    labels (encode X tag gs) = gs.map (item (Box.onHulls X) t) := by
  rw [labels,encode,List.map_map]
  exact List.map_congr_left (fun l hl => label_eq X tag ht l hl)

end DSA.Machine.Boxing.Layers
