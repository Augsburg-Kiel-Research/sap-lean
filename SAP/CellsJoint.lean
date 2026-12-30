/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsGraphOutput
public import SAP.Mixed

@[expose] public section

/-!
# Joint search for explicit placements and cells

The vertices at a cut are witnesses from the ordinary explicit sweep.
Reaching a vertex incurs the difference between its optimal prefix score
and what we just obtained by extending the previous vertex. This
nonnegative charge telescopes along the path. Only the frontier of a
witness is used for future feasibility tests.
-/
namespace SAP.Cells
open DSA.Sweep Explicit

structure Board {ι : Type} (I : Instance ι) (m k : ℕ) where
  T : Schedule I m
  grid : List ℚ
  permit : ι → ℚ → Bool
  lo : Fin k → ℚ
  width : Fin k → ℚ

namespace Board
variable {ι : Type} {I : Instance ι} {m k : ℕ} (B : Board I m k)
    [DecidableEq ι]

def row (seen future : List ι) :=
  Sweep.dp (pay I) (touches I.Meet) (check I B.grid B.permit) B.grid.length seen future

def allRows : List ι → List ι → List (ι → ℕ)
  | [],xs => B.row [] xs
  | i::seen,xs => B.row (i::seen) xs ++ allRows seen (i::xs)

def table := B.allRows B.T.ids []

abbrev Vertex := {x : ι → ℕ // x ∈ B.table}

def initial : B.Vertex := ⟨fun _ => 0, by
    have h (seen future : List ι) : (fun _ => 0) ∈ B.allRows seen future := by
      induction seen generalizing future with
      | nil => simp [allRows,row,Sweep.dp]
      | cons i xs ih => exact List.mem_append_right _ (ih _)
    exact h _ _⟩

theorem row_mem {seen xs : List ι} (hs : xs.reverse ++ seen = B.T.ids)
    {x : ι → ℕ} (hx : x ∈ B.row seen xs) : x ∈ B.table := by
  rw [table,← hs]
  have ha : x ∈ B.allRows seen xs := by
    cases seen with
    | nil => exact hx
    | cons i seen => exact List.mem_append_left _ hx
  clear hx hs
  induction xs generalizing seen with
  | nil => simpa
  | cons i xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (seen := i::seen) (List.mem_append_right _ ha)

def value (I : Instance ι) (seen : List ι) (x : ι → ℕ) := Sweep.score (pay I) seen x

def labels (I : Instance ι) (seen xs : List ι) (x : ι → ℕ) := key (touches I.Meet) seen xs x

def legal (seen : List ι) (x : ι → ℕ) := check I B.grid B.permit seen x

structure Arc where
  task : ι
  src : B.Vertex
  dst : B.Vertex
  code : ℕ

def past (i : ι) := (B.T.ids.reverse.takeWhile fun j => j != i).reverse
def future (i : ι) := (B.T.ids.reverse.dropWhile fun j => j != i).tail

theorem splits {i : ι} {seen xs : List ι} (hs : seen.reverse ++ i::xs = B.T.ids.reverse) :
    B.past i = seen ∧ B.future i = xs := by
  have hn := List.nodup_reverse.mpr B.T.nodup
  rw [← hs] at hn
  have hi : i ∉ seen.reverse := fun h =>
    (List.nodup_append.mp hn).2.2 i h i List.mem_cons_self rfl
  unfold past future
  rw [← hs]
  have ht (u : List ι) (hu : i ∉ u) :
      ((u ++ i::xs).takeWhile fun j => j != i) = u ∧
      ((u ++ i::xs).dropWhile fun j => j != i) = i::xs := by
    induction u with
    | nil => simp
    | cons a u ih =>
      have h : a ≠ i := fun e => hu (List.mem_cons.mpr (.inl e.symm))
      obtain ⟨h₁,h₂⟩ := ih fun e => hu (List.mem_cons_of_mem _ e)
      simp [h,h₁,h₂]
  rw [(ht _ hi).1,(ht _ hi).2]
  simp

def base := run I B.grid B.permit B.T.ids

def test (i : ι) (x y : B.Vertex) (n : ℕ) :=
  let s := i::B.past i
  let z := put x.val i n
  B.legal s z && B.legal s y.val &&
    decide (labels I s (B.future i) y.val = labels I s (B.future i) z ∧
      value I s z ≤ value I s y.val ∧
      (B.future i = [] → I.value B.base.tasks ≤ value I s y.val))

def edges (i : ι) (x : B.Vertex) :=
  B.table.attach.flatMap fun y =>
    ((List.range (B.grid.length+1)).filter (B.test i x y)).map (fun n =>
      (⟨i,x,y,n⟩ : B.Arc))

def fee (a : B.Arc) :=
  max 0 (value I (a.task::B.past a.task) a.dst.val -
    value I (B.past a.task) a.src.val - pay I a.task a.code)

def openCell (i : ι) (n : ℕ) (c : Fin k) :=
  B.lo c + B.width c ≤ addr B.grid n ∨ addr B.grid n + I.height i ≤ B.lo c

instance openDec (i : ι) (n : ℕ) (c : Fin k) : Decidable (B.openCell i n c) := by
  unfold openCell
  infer_instance

def limit (a : B.Arc) (c : Fin k) :=
  if a.code = 0 ∨ B.openCell a.task a.code c then m else B.T.first a.task

def mayUse (a : B.Arc) (c : Fin k) :=
  decide (a.code = 0 ∧ ∀ j ∈ B.past a.task, a.src.val j ≠ 0 →
    I.Meet a.task j → B.openCell j (a.src.val j) c)

def graph : Graph ι B.Vertex B.Arc k where
  start := B.initial
  vertices := B.table.attach
  covered := List.mem_attach _
  edges := B.edges
  dst := Arc.dst
  limit := B.limit
  allowed := B.mayUse
  loss := B.fee
  nonneg _ := le_max_left _ _

theorem mem_edges {i : ι} {seen xs : List ι} (hs : seen.reverse ++ i::xs = B.T.ids.reverse)
    {x : B.Vertex} {a : B.Arc} :
    a ∈ B.graph.edges i x ↔ a.task = i ∧ a.src = x ∧ a.code ≤ B.grid.length ∧
      B.legal (i::seen) (put x.val i a.code) ∧ B.legal (i::seen) a.dst.val ∧
      labels I (i::seen) xs a.dst.val = labels I (i::seen) xs (put x.val i a.code) ∧
      value I (i::seen) (put x.val i a.code) ≤ value I (i::seen) a.dst.val ∧
      (xs = [] → I.value B.base.tasks ≤ value I (i::seen) a.dst.val) := by
  obtain ⟨hp,hf⟩ := B.splits hs
  obtain ⟨t,u,v,n⟩ := a
  simp only [graph,edges,List.mem_flatMap,List.mem_attach,true_and,List.mem_map,
    List.mem_filter,List.mem_range,test,Bool.and_eq_true,decide_eq_true_eq,hp,hf,
    Arc.mk.injEq, Nat.lt_succ_iff]
  constructor
  · rintro ⟨y,n',⟨h,⟨ha,hb⟩,hd⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,h,ha,hb,hd⟩
  · rintro ⟨rfl,rfl,h,ha,hb,hd⟩
    exact ⟨v,n,⟨h,⟨ha,hb⟩,hd⟩,rfl,rfl,rfl,rfl⟩

theorem fee_eq {i : ι} {seen xs : List ι} (hs : seen.reverse ++ i::xs = B.T.ids.reverse)
    {x : B.Vertex} {a : B.Arc} (ha : a ∈ B.graph.edges i x) :
    B.graph.loss a = value I (i::seen) a.dst.val - value I seen x.val - pay I i a.code := by
  have hn := List.nodup_reverse.mpr B.T.nodup
  rw [← hs] at hn
  have hi : i ∉ seen := fun h =>
    (List.nodup_append.mp hn).2.2 i (List.mem_reverse.mpr h) i List.mem_cons_self rfl
  obtain ⟨ht,hx,_,_,_,_,hv,_⟩ := (B.mem_edges hs).mp ha
  change B.fee a = _
  rw [fee,ht,hx,(B.splits hs).1,max_eq_right]
  unfold value at *
  rw [Sweep.score_put _ hi] at hv
  linarith

end Board
end SAP.Cells
