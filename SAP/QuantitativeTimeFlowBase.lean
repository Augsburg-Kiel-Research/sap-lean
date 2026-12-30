/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowTable

@[expose] public section

/-! Base row of the segment table and its adjacency predicate. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {F : Ω → Flow A}
    {i j : ∀ x, (F x).E}
    {s t : ∀ x, Option (F x).E} {n : Ω → ℤ}
    {l : ∀ x, List (F x).E} {v : ∀ x, (F x).Sol}
    {b : ∀ x, Option (F x).Sol} {g : ∀ x, (F x).Table}

theorem HasFlow.start (h : HasFlow e F) (hs : HasEnd e F s) :
    Runs e (fun x => (F x).L.start (s x)) := by
  let c := read (fun x => (s x).toList) e (fun x => ⇑(F x).key)
  refine HasMaybe.elim hs (.const 0) _ ?_
  exact (h.info Cursor.w (Runs.input c).fst (i := fun u => u.item)
    (Runs.item _ _ _)).1.plus (.const 1)

theorem HasFlow.stop (h : HasFlow e F) (ht : HasEnd e F t) :
    Runs e (fun x => (F x).L.stop (t x)) := by
  let c := read (fun x => (t x).toList) e (fun x => ⇑(F x).key)
  refine HasMaybe.elim ht h.timed.times _ ?_
  exact (h.info Cursor.w (Runs.input c).fst (i := fun u => u.item)
    (Runs.item _ _ _)).1

theorem HasFlow.adj (h : HasFlow e F) (hs : HasEnd e F s) (ht : HasEnd e F t) :
    Runs e (fun x => decide ((F x).L.Adj (s x) (t x))) := by
  let c := read (fun x => (s x).toList) e (fun x => ⇑(F x).key)
  have hc : HasFlow c (fun u => F u.w) := h.capture
  have hi : HasNode c (fun u => F u.w) (fun u => u.item) := Runs.item _ _ _
  have hb : HasEnd c (fun u => F u.w) (fun u => t u.w) := ht.capture
  let d := read (fun u : Cursor (fun x => (s x).toList) => (t u.w).toList) c (fun u => ⇑(F u.w).key)
  have hk := Scan.forallMem hs (fun x i => ∀ j ∈ (t x).toList, (F x).L.dst i = (F x).L.src j)
    (Scan.forallMem hb _ (hc.linked Cursor.w (Runs.input d).fst (i := fun v => v.w.item)
      (j := fun v => v.item) hi.capture (Runs.item _ _ _)))
  apply (((h.start hs).equal (h.stop ht)).conj hk).congr
  intro x
  simp [Layers.Adj]

theorem HasFlow.empty (h : HasFlow e F) :
    HasSol e F (fun x => Layers.empty (F x).D.Label (F x).E) :=
  (Runs.const []).pair h.timed.data.skip

theorem HasFlow.base (h : HasFlow e F) :
    HasStore e F (fun x => (F x).L.base) := by
  apply h.write
  have hc : HasFlow (visitPairs e F) (fun u => F u.w) := h.capture
  apply ((hc.adj HasEnd.left HasEnd.right).branch hc.empty.single (.const [])).congr
  intro x
  simp only [Layers.base]
  split <;> rfl

end Low

end SAP.Runtime
