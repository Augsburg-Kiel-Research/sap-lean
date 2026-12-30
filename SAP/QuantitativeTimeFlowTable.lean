/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlow

@[expose] public section

/-! Generating boundary pairs and reading any computed segment value. -/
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


abbrev Flow.pairs (P : Flow A) := P.L.keys
abbrev visitPairs (e : Ω → R) (F : Ω → Flow A) :=
  read (fun x => (F x).pairs) e (fun x => (F x).pairKey)

theorem HasFlow.keys (h : HasFlow e F) :
    Scan e (fun x => (F x).pairs) (fun x => (F x).pairKey) := by
  let slots := fun x => none :: (F x).L.edges.map some
  let key := fun x => singletonKey (F x).key
  have hh : Scan e slots (fun x => key x) :=
    Scan.cons (Scan.mapTo h.nodes _ _ (Runs.item _ _ _).single) (.const [])
  refine Scan.bind hh (fun x i => (slots x).map (fun j => (i,j))) (fun x => (F x).pairKey) ?_
  let c := read slots e (fun x => key x)
  have hc : Scan c (fun u => slots u.w) (fun u => key u.w) := hh.capture
  have hi : HasEnd c (fun u => F u.w) (fun u => u.item) := Runs.item _ _ _
  exact Scan.mapTo hc _ _ (hi.capture.pair (Runs.item _ _ _))

theorem HasEnd.left : HasEnd (visitPairs e F) (fun u => F u.w) (fun u => u.item.1) :=
  (Runs.item _ _ _).fst

theorem HasEnd.right : HasEnd (visitPairs e F) (fun u => F u.w) (fun u => u.item.2) :=
  (Runs.item _ _ _).snd

theorem HasFlow.write (h : HasFlow e F) (g : ∀ x, (F x).Table)
    (hg : HasSomeSol (visitPairs e F) (fun u => F u.w) (fun u => g u.w u.item.1 u.item.2)) :
    HasStore e F g := by
  refine Scan.map h.keys _ ?_
  exact (Runs.item _ _ _).pair hg

variable [DecidableEq A]
omit [Code A] in
private theorem row_look (P : Flow A) (g : P.Table) (s t : Option P.E) :
    ((P.row g).lookup (P.pairKey (s,t))).getD [] = P.someSol (g s t) := by
  let l := none :: P.L.edges.map some
  have ha (a : Option P.E) : a ∈ l := by cases a <;> simp [l,P.L.all]
  have hk : (s,t) ∈ P.L.keys := List.mem_product.mpr ⟨ha s,ha t⟩
  unfold Flow.row
  revert hk
  induction P.L.keys with
  | nil => simp
  | cons p l ih =>
    intro hk
    by_cases h : (s,t) = p
    · simp [← h]
    · have he := ih ((List.mem_cons.mp hk).resolve_left h)
      have hn : P.pairKey (s,t) ≠ P.pairKey p := P.pairKey.injective.ne h
      simpa only [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr hn,
        beq_eq_false_iff_ne.mpr hn.symm,Bool.false_eq_true,ite_false] using he

theorem HasStore.read (h : HasStore e F g) (hs : HasEnd e F s) (ht : HasEnd e F t) :
    HasSomeSol e F (fun x => g x (s x) (t x)) :=
  ((h.lookup (hs.pair ht)).getD (.const [])).congr fun x => row_look (F x) _ _ _

end Low

end SAP.Runtime
