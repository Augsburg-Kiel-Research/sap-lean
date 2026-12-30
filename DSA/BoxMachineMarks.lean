/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineDraw
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

@[expose] public section

/-!
# Polynomial-time marked-slot tests

The old table contains previously colored jobs, the unassigned list
determines the current support. Quantification over slots is reduced to
pairwise endpoint comparisons. Only the resulting rational marks are sorted.
-/

namespace DSA.Machine.Boxing
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Algorithm

abbrev Call := List Entry × List Item
def callCode := encProd (encList entryCode) (encList itemCode)

def meet (i j : Item) :=
  decide (i.1.1 < j.1.2.1) && decide (j.1.1 < i.1.2.1)

def changes (i j : Item) :=
  decide (j.1.1 < i.1.1) || decide (i.1.2.1 < j.1.2.1)

def touched (p : Call) := p.1.filter fun e => p.2.any (meet e.1)

def forbidden (p : Call) := (touched p).map Prod.snd

def moving (p : Call) := (touched p).filter fun e => p.2.any (changes e.1)

def ordered (l : List ℚ) := l.dedup.mergeSort fun a b => decide (a ≤ b)

def eventMarks (p : Call) (u : ℚ) :=
  let v := moving p
  ordered (u :: ((v.map (fun e => e.1.1.1)) ++ (v.map (fun e => e.1.1.2.1))))

def contact (l : List ℚ) (i : Item) :=
  l.any (fun m => decide (i.1.1 ≤ m) && decide (m < i.1.2.1))

def split (l : List ℚ) (xs : List Item) :=
  (xs.filter (contact l),xs.filter (fun i => !contact l i))

theorem meet_time : ComputableInPolyTime (fun p : Item × Item => meet p.1 p.2)
    (encProd itemCode itemCode) encBool := by
  unfold meet itemCode rowCode
  fun_prop

theorem changes_time : ComputableInPolyTime (fun p : Item × Item => changes p.1 p.2)
    (encProd itemCode itemCode) encBool := by
  unfold changes itemCode rowCode
  fun_prop

theorem affected_time {test : Item → Item → Bool}
    (ht : ComputableInPolyTime (fun p : Item × Item => test p.1 p.2)
      (encProd itemCode itemCode) encBool) :
    ComputableInPolyTime (fun p : List Item × Entry => p.1.any (test p.2.1))
      (encProd (encList itemCode) entryCode) encBool :=
  anyWith ht ((fst itemCode encUnary).comp (snd _ _)) (fst _ _)

theorem touched_time : ComputableInPolyTime touched callCode (encList entryCode) :=
  filterWith (affected_time meet_time) (snd _ _) (fst _ _)

theorem forbidden_time : ComputableInPolyTime forbidden callCode (encList encUnary) :=
  (ComputableInPolyTime.map (snd itemCode encUnary)).comp touched_time

theorem moving_time : ComputableInPolyTime moving callCode (encList entryCode) :=
  filterWith (affected_time changes_time) (snd _ _) touched_time

theorem ordered_time : ComputableInPolyTime ordered (encList encRat) (encList encRat) := by
  refine mergeSortWithInput (r := fun (_ : List ℚ) (i j : ℚ) => i ≤ j)
    (dedup id') ?_ (fun _ _ _ _ => le_trans) (fun _ _ _ => le_total _ _)
  unfold encCapturedComparison
  fun_prop

theorem eventMarks_time : ComputableInPolyTime (fun p : Call × ℚ => eventMarks p.1 p.2)
    (encProd callCode encRat) (encList encRat) := by
  have left : ComputableInPolyTime (fun e : Entry => e.1.1.1) entryCode encRat := by
    unfold entryCode itemCode rowCode
    fun_prop
  have right : ComputableInPolyTime (fun e : Entry => e.1.1.2.1) entryCode encRat := by
    unfold entryCode itemCode rowCode
    fun_prop
  have hu := moving_time.comp (fst callCode encRat)
  have he := (listAppend encRat).comp (((ComputableInPolyTime.map left).comp hu).prod
    ((ComputableInPolyTime.map right).comp hu))
  exact ordered_time.comp ((cons _).comp ((snd _ _).prod he))

theorem contact_time : ComputableInPolyTime (fun p : List ℚ × Item => contact p.1 p.2)
    (encProd (encList encRat) itemCode) encBool := by
  have ht : ComputableInPolyTime (fun p : Item × ℚ =>
      decide (p.1.1.1 ≤ p.2) && decide (p.2 < p.1.1.2.1))
      (encProd itemCode encRat) encBool := by
    unfold itemCode rowCode
    fun_prop
  exact anyWith ht (snd _ _) (fst _ _)

theorem split_time : ComputableInPolyTime (fun p : List ℚ × List Item => split p.1 p.2)
    (encProd (encList encRat) (encList itemCode))
    (encProd (encList itemCode) (encList itemCode)) :=
  (filterWith contact_time (fst _ _) (snd _ _)).prod
    (filterWith (bool_not.comp contact_time) (fst _ _) (snd _ _))

theorem ordered_eq (l : List ℚ) : ordered l = l.toFinset.sort := by
  have he : (ordered l).toFinset = l.toFinset := by
    ext; simp [ordered]
  conv_rhs => rw [← he]
  symm
  apply (List.toFinset_sort (· ≤ ·) (List.Nodup.mergeSort (List.nodup_dedup _))).mpr
  apply List.Pairwise.imp _ (List.pairwise_mergeSort
    (le := fun (i j : ℚ) => decide (i ≤ j)) _ _ l.dedup)
  · intro _ _ h
    exact of_decide_eq_true h
  · intro i j k hij hjk
    exact decide_eq_true (le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk))
  · intro i j
    simp [le_total]

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) (as xs : List ι) (c : ι → ℕ)

def call : Call := (as.map (fun i => (item X tag i,c i)),xs.map (item X tag))

theorem touched_eq :
    touched (call X tag as xs c) =
      (as.filter (fun i => xs.any fun j => decide (X.Meet i j))).map
        (fun i => (item X tag i,c i)) := by
  unfold touched call
  simp only [List.filter_map,List.any_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro i _
  simp [meet,item,Instance.Meet,Function.comp_def]
  rfl

variable [DecidableEq ι]

theorem forbidden_eq : (forbidden (call X tag as xs c)).toFinset =
    (used X as.toFinset xs).image c := by
  rw [forbidden,touched_eq,List.map_map,List.toFinset_map,List.toFinset_filter]
  rfl

theorem eventMarks_eq (u : ℚ) :
    eventMarks (call X tag as xs c) u = markers X as.toFinset xs u := by
  let v := (as.filter (fun i => xs.any fun j => decide (X.Meet i j))).filter
    (fun i => xs.any fun j => decide (X.start j < X.start i ∨ X.stop i < X.stop j))
  have hv : v.toFinset = varying X as.toFinset xs := by
    unfold v
    rw [List.toFinset_filter,List.toFinset_filter]
    rfl
  have he : moving (call X tag as xs c) = v.map (fun i => (item X tag i,c i)) := by
    rw [moving,touched_eq,List.filter_map]
    apply congrArg (List.map _)
    apply List.filter_congr
    intro i _
    simp [call,changes,item,List.any_map,Function.comp_def]
    rfl
  unfold eventMarks markers
  dsimp only
  rw [he,ordered_eq,List.toFinset_cons,List.toFinset_append,List.map_map,List.map_map,
    List.toFinset_map,List.toFinset_map,hv]
  rfl

omit [DecidableEq ι] in
theorem split_eq (l : List ℚ) :
    split l (xs.map (item X tag)) =
      ((xs.filter (Box.hits X l)).map (item X tag),
       (xs.filter fun i => !Box.hits X l i).map (item X tag)) := by
  have he (i : ι) : contact l (item X tag i) = Box.hits X l i := by
    simp [contact,item,Box.hits,Box.active,Instance.Active]
    rfl
  simp [split,List.filter_map,Function.comp_def,he]

end DSA.Machine.Boxing
