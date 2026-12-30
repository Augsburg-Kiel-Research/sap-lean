/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineStrips

@[expose] public section

/-!
# Machine implementation of grouping at a common slot

Tie breaking is exactly the one of the list algorithm. The binary
parameters are not assumed small in terms of the number of records.
-/

namespace DSA.Machine.Boxing
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Group := List Item × List (List Item)
def groupCode := encProd (encList itemCode) (encList (encList itemCode))

def group (p : StripInput) : Group :=
  let m := p.1.1 * p.1.2 * p.1.2
  let ys := sort true p.2
  let zs := sort false (ys.drop m)
  (ys.take m ++ zs.take m,strips (p.1,zs.drop m))

theorem group_time : ComputableInPolyTime group (batchCode itemCode) groupCode := by
  have hq : ComputableInPolyTime (fun p : StripInput => p.1) (batchCode itemCode) paramsCode :=
    fst _ _
  have hx : ComputableInPolyTime (fun p : StripInput => p.2) (batchCode itemCode)
      (encList itemCode) := snd _ _
  have hm := binary_mul.comp ((binary_mul.comp hq).prod hq.snd')
  have hy := sort_time.comp ((const true).prod hx)
  have hz := sort_time.comp ((const false).prod (drop_time hy hm))
  exact ((listAppend _).comp ((take_time hy hm).prod (take_time hz hm))).prod
    (strips_time.comp (hq.prod (drop_time hz hm)))

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) {b : ℕ}

def orientation (d : Bool) := if d then Box.byStart X else Box.byStop X

theorem sort_item (d : Bool) (xs : List ι) :
    sort d (xs.map (item X tag)) = ((orientation X d).sort xs).map (item X tag) := by
  cases d
  · exact (List.map_mergeSort (r := fun i j => decide (X.stop j ≤ X.stop i))
      (s := fun i j : Item => decide (j.1.2.1 ≤ i.1.2.1)) (l := xs) (f := item X tag)
      (fun _ _ _ _ => rfl)).symm
  · exact (List.map_mergeSort (r := fun i j => decide (X.start i ≤ X.start j))
      (s := fun i j : Item => decide (i.1.1 ≤ j.1.1)) (l := xs) (f := item X tag)
      (fun _ _ _ _ => rfl)).symm

theorem chunks_item (hb : 0 < b) (s : ℕ) (xs : List ι) :
    chunks b s (xs.map (item X tag)) =
      (Box.batches b s xs).map (List.map (item X tag)) := by
  rw [chunks_eq hb]
  induction s generalizing xs with
  | zero => rfl
  | succ s ih =>
    rw [Box.batches,Box.batches,List.isEmpty_map]
    split
    · rfl
    · rw [List.map_cons,List.map_take,← List.map_drop,ih]

theorem advance_item (hb : 0 < b) (s : ℕ) (steps : List Item) (d : Bool)
    (xs : List ι) (prev : List (List Item)) :
    (steps.foldl (advance (b,s)) (d,xs.map (item X tag),prev)).2.2 =
      prev ++ (Box.strips b s steps.length (orientation X d) (orientation X (!d)) xs).map
        (List.map (item X tag)) := by
  induction steps generalizing xs d prev with
  | nil => simp [Box.strips]
  | cons i steps ih =>
    rw [List.foldl_cons,advance]
    dsimp only
    rw [sort_item,← List.map_take,← List.map_drop,sort_item,chunks_item X tag hb,ih,
      List.length_cons,Box.strips,List.map_append,List.append_assoc,Bool.not_not]

def represent (tag : ι ↪ ℕ) (g : Box.Cohort ι) : Group :=
  (g.residual.map (item X tag),g.ordinary.map (List.map (item X tag)))

theorem group_spec (hb : 0 < b) (s : ℕ) (xs : List ι) :
    group ((b,s),xs.map (item X tag)) = represent X tag (Box.cohort X b s xs) := by
  unfold group
  dsimp only
  rw [sort_item,← List.map_drop,sort_item,← List.map_take,← List.map_take,← List.map_drop,
    strips,advance_item X tag hb,List.length_map,List.nil_append]
  unfold represent Box.cohort Box.group
  rw [List.map_append]
  rfl

end DSA.Machine.Boxing
