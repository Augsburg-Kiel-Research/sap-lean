/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

import SAP
meta import SAP

namespace SAP.Tests

def empty : Instance (Fin 0) where
  start := Fin.elim0
  stop := Fin.elim0
  height := Fin.elim0
  valid i := Fin.elim0 i
  pos i := Fin.elim0 i
  capacity := 1
  cap_pos := zero_lt_one
  profit := Fin.elim0
  profit_nonneg i := Fin.elim0 i

#guard (empty.exactSolve []).tasks.card == 0

/-- Two touching jobs can share their address. The other job spans the cut. -/
def cut (C : ℚ) (hc : 0 < C) : Instance (Fin 3) where
  start i := if i.val = 1 then 1 else 0
  stop i := if i.val = 0 then 1 else 2
  height i := if i.val = 2 then 1 else 1/2
  valid i := by
    split <;> split <;> norm_num
    omega
  pos i := by split <;> norm_num
  capacity := C
  cap_pos := hc
  profit i := if i.val = 2 then 5/2 else 3/2
  profit_nonneg i := by split <;> norm_num

def score (X : Instance (Fin 3)) := X.value (X.exactSolve [2,1,0]).tasks
#guard score (cut (3/2) (by norm_num)) == 11/2
#guard score (cut 1 (by norm_num)) == 3
#guard score (cut (1/3) (by norm_num)) == 0

/-- Labels must remain distinct even if all four input entries coincide. -/
def copies : Instance (Fin 3) where
  start _ := 0
  stop _ := 1
  height _ := 1
  valid _ := zero_lt_one
  pos _ := zero_lt_one
  capacity := 2
  cap_pos := by norm_num
  profit _ := 1
  profit_nonneg _ := zero_le_one

#guard score copies == 2

example : copies.Optimal (copies.exactSolve (List.finRange 3)) :=
  copies.exactSolve_optimal (List.nodup_finRange _) (by simp)

end SAP.Tests

namespace SAP.Tests
def sweepScore (X : Instance (Fin 3)) (q : ℕ) :=
  X.value (Explicit.large X q [2,1,0]).tasks
#guard sweepScore (cut (3/2) (by norm_num)) 3 == 11/2
#guard sweepScore (cut (3/2) (by norm_num)) 2 == 5/2
#guard sweepScore (cut 1 (by norm_num)) 2 == 3
#guard sweepScore copies 2 == 2
#guard sweepScore (cut (1/3) (by norm_num)) 3 == 0
#guard (Explicit.large empty 1 []).tasks.card == 0
end SAP.Tests

namespace SAP.Tests
open Dissection
/-- Each child supplies a compatible placement. A rule returning to the
same state cannot improve the incumbent by counting a second copy. -/
def choices : Candidates copies (Fin 3) where
  name i := i
  addr i := if i.val = 0 then 0 else 1
  nonneg i := by split <;> norm_num
  top i := by unfold copies; split <;> norm_num

def root : Finset (Fin 3) := {0,1,2}
def nodes : List (Region (Fin 3)) := [root,{0},{1},{2}]
def rules (s : Region (Fin 3)) : List (Rule (Fin 3)) :=
  if s = root then [⟨∅,{root}⟩,⟨∅,{{0},{1}}⟩,⟨{2},∅⟩] else [⟨s,∅⟩]

#guard (choices.run nodes rules root).tasks == {0,1}
#guard copies.value (choices.run nodes rules root).tasks == 2
end SAP.Tests

namespace SAP.Tests
open Dissection
def badCuts : Proposals (Fin 3) :=
  [(root,⟨root,∅⟩), (root,⟨{1},{{2}}⟩), (root,⟨∅,{{1},{2}}⟩),
   (root,⟨∅,{{0,1}}⟩)]

#guard (choices.optimize root nodes badCuts).tasks == ∅
#guard (choices.optimize root nodes
    (badCuts ++ nodes.flatMap fun A => (rules A).map (A, ·))).tasks == {0,1}
end SAP.Tests

namespace SAP.Tests
open Dissection
def box (s : Region (Fin 3)) : Disk (Fin 3) := ⟨s,∅,Finset.disjoint_empty_right _⟩
def menu : Menu (Fin 3) := ⟨[0,1,2],[box root,box {0},box {1}],1,2⟩
#guard (menu.solve choices (box root)).tasks == {0,1}
example : copies.Valid (menu.solve choices (box root)) := menu.valid choices _
end SAP.Tests

namespace SAP.Tests
#guard Tiny.level (1/8) == -3
#guard Tiny.level (7/8) == -1
#guard Tiny.level (1/9) == -4
#guard Tiny.level (17/8) == 1
#guard Tiny.level (2^43 / 3) == 41
end SAP.Tests

namespace SAP.Tests
open Contact
#guard (Time.body (cut 1 (by norm_num)) 0).hi == 9
#guard (Time.body (cut 1 (by norm_num)) 1).lo == 10
#guard (candidates copies [0,1,2] [0] []).length == 18
#guard (candidates copies [0,1,2] [2] []).length == 0
#guard (Dissection.Trace.initial [1,2,2,3] (fun n : ℕ => (n:ℚ))) ==
  [∅,{1},{1,2},{1,2},{1,2,3}]
#guard (Dissection.Trace.boxes [(1:ℚ),2] id id id id).length == 81
end SAP.Tests

namespace SAP.Tests
open SAP.Runtime Turing.MultiTapeTM

/-- Check the list order at both ends of the machine. The two copies
are selected by identifier even though their four input fields agree. -/
def reordered : Source :=
  ⟨Fin 3,copies,[2,0,1],by decide,by decide⟩

#guard reordered.data == (2,[(0,1,1,1),(0,1,1,1),(0,1,1,1)])
#guard reordered.answer ⟨({0,2} : Finset (Fin 3)),fun (i : Fin 3) => if i = 0 then 1 else 0⟩ ==
  [(true,0),(true,1),(false,0)]

example : (code : Input ↪ List Bool) =
    encProd encRat (encList (encProd encRat (encProd encRat (encProd encRat encRat)))) := rfl
example : (code : Output ↪ List Bool) = encList (encProd encBool encRat) := rfl
example : (code : Input ↪ List Bool) = Lower.Tape.outputCode := rfl

example : PolynomialApprox (3/2 - 1/2^128) := approximation

end SAP.Tests
