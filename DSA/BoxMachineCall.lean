/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineRead

@[expose] public section

/-!
# One call of the outer marked-slot recursion

An empty mark list denotes a fresh call. A nonempty mark list dispatches
the remaining requests to their gaps. Inherited colors are carried in a
table. Its order is irrelevant since only the forbidden set is read.
-/

namespace DSA.Machine.Boxing.Outer
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Core := Params × Call
abbrev Task := List ℚ × Core
abbrev Answer := List Entry × List (List Item)
def coreCode := encProd paramsCode callCode
def code := encProd (encList encRat) coreCode
def resultCode := encProd (encList entryCode) (encList (encList itemCode))

def firstStart (xs : List Item) := (xs.map fun i => i.1.1).headD 0

def marks (p : Core) := eventMarks p.2 (firstStart p.2.2)

def hit (p : Core) := (split (marks p) p.2.2).1

def unhit (p : Core) := (split (marks p) p.2.2).2

def median (p : Core) := Median.execute (p.1,marks p,hit p)

def residue (p : Core) := (median p).1.take (hit p).length

def table (p : Core) := draw (forbidden p.2,residue p)

def work (q : Task) : Answer :=
  if q.1.isEmpty then (align (table q.2) (residue q.2),(median q.2).2) else ([],[])

def inherited (p : Core) :=
  let keep := (hit p).filter fun i => decide (i ∈ residue p)
  p.2.1 ++ align (table p) keep

def branch (p : Core) : Task := (marks p,p.1,inherited p,unhit p)

def sameGap (ms : List ℚ) (t : ℚ) (i : Item) :=
  decide (Box.key ms i.1.1 = Box.key ms t)

def dispatch (q : Task) : List Task :=
  let p := q.2
  let xs := p.2.2
  let test := sameGap q.1 (firstStart xs)
  [([],p.1,p.2.1,xs.filter test),(q.1,p.1,p.2.1,xs.filter (fun i => !test i))]

def children (q : Task) : List Task :=
  if q.2.2.2.isEmpty then [] else if q.1.isEmpty then [branch q.2] else dispatch q

def count (q : Task) := 4*q.2.2.2.length+1

def collect (gs : List Answer) : Answer := (gs.flatMap Prod.fst,gs.flatMap Prod.snd)

def execute (q : Task) : Answer := collect (Stack.visit children work count q)

theorem firstStart_time : ComputableInPolyTime firstStart (encList itemCode) encRat :=
  listHeadDWithInput (ComputableInPolyTime.map
    ((fst encRat (encProd encRat encRat)).comp (fst rowCode encUnary))) (const 0)

theorem marks_time : ComputableInPolyTime marks coreCode (encList encRat) := by
  have h := snd paramsCode callCode
  exact eventMarks_time.comp (h.prod (firstStart_time.comp h.snd'))

theorem split_core_time :
    ComputableInPolyTime (fun p : Core => split (marks p) p.2.2) coreCode
      (encProd (encList itemCode) (encList itemCode)) :=
  split_time.comp (marks_time.prod (snd paramsCode callCode).snd')

theorem median_time : ComputableInPolyTime median coreCode groupCode :=
  Median.execute_time.comp ((fst _ _).prod (marks_time.prod split_core_time.fst'))

theorem residue_time : ComputableInPolyTime residue coreCode (encList itemCode) :=
  listTakeWithInput median_time.fst' ((length itemCode).comp split_core_time.fst')

theorem table_time : ComputableInPolyTime table coreCode (encList entryCode) :=
  draw_time.comp ((forbidden_time.comp (snd _ _)).prod residue_time)

theorem inherited_time : ComputableInPolyTime inherited coreCode (encList entryCode) := by
  have he : ComputableInPolyTime (fun p : List Item × Item => decide (p.2 ∈ p.1))
      (encProd (encList itemCode) itemCode) encBool := decide_mem (fst _ _) (snd _ _)
  have ht := filterWith he residue_time split_core_time.fst'
  exact (listAppend entryCode).comp ((snd paramsCode callCode).fst'.prod
    (align_time.comp (table_time.prod ht)))

theorem branch_time : ComputableInPolyTime branch coreCode code :=
  marks_time.prod ((fst _ _).prod (inherited_time.prod split_core_time.snd'))

theorem work_time : ComputableInPolyTime work code resultCode := by
  have h := id' (encIn := code)
  exact ((listIsEmpty (encA := encRat)).comp h.fst').ite
    (((align_time.comp (table_time.prod residue_time)).prod median_time.snd').comp h.snd')
    (const ([],[]))

theorem key_time : ComputableInPolyTime (fun p : List ℚ × ℚ => Box.key p.1 p.2)
    (encProd (encList encRat) encRat) (encList encRat) :=
  filterWith (rat_le' (snd _ _) (fst _ _)) (snd _ _) (fst _ _)

theorem sameGap_time :
    ComputableInPolyTime (fun p : (List ℚ × ℚ) × Item => sameGap p.1.1 p.1.2 p.2)
      (encProd (encProd (encList encRat) encRat) itemCode) encBool := by
  have h := fst (encProd (encList encRat) encRat) itemCode
  have hi := (snd (encProd (encList encRat) encRat) itemCode).fst'.fst'
  exact decide_eq' (key_time.comp (h.fst'.prod hi)) (key_time.comp h)

theorem dispatch_time : ComputableInPolyTime dispatch code (encList code) := by
  have h := id' (encIn := code)
  have hx := h.snd'.snd'.snd'
  have ht := h.fst'.prod (firstStart_time.comp hx)
  have hl := filterWith sameGap_time ht hx
  have hr := filterWith (bool_not.comp sameGap_time) ht hx
  have first := (const (encOut := encList encRat) []).prod
    (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod hl))
  have second := h.fst'.prod (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod hr))
  exact (cons code).comp (first.prod ((cons code).comp (second.prod (const []))))

theorem children_time : ComputableInPolyTime children code (encList code) := by
  have h := id' (encIn := code)
  exact ((listIsEmpty (encA := itemCode)).comp h.snd'.snd'.snd').ite (const [])
    (((listIsEmpty (encA := encRat)).comp h.fst').ite
      ((cons code).comp ((branch_time.comp h.snd').prod (const []))) dispatch_time)

theorem count_time : ComputableInPolyTime count code encUnary :=
  unary_succ.comp (unary_mul.comp ((const 4).prod
    ((length itemCode).comp (id' (encIn := code)).snd'.snd'.snd')))

theorem collect_time : ComputableInPolyTime collect (encList resultCode) resultCode := by
  have h := snd encBool resultCode
  exact (flatMapWith h.fst' (const false) id').prod (flatMapWith h.snd' (const false) id')

end DSA.Machine.Boxing.Outer
