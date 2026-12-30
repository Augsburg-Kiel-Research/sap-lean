/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowFill
public import SAP.QuantitativeTimeTrialsBand
public import SAP.QuantitativeTimeSorts

@[expose] public section

/-! Compiling the marked trial and inserting the result at one pair of boundaries. -/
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

variable [DecidableEq A]
open Rows.Bands

theorem sortInts (e : Ω → R) : Sorts e (fun _ => Function.Embedding.refl ℤ) := by
  constructor
  intro Γ B _ q z hz i j hi hj
  exact hi.leZ hj

omit [DecidableEq A] in
theorem HasFlow.tags (h : HasFlow e F) : Runs e (fun x => (F x).L.tags) := by
  let c := read (fun x => (F x).L.edges) e (fun x => ⇑(F x).key)
  have ht := Scan.map h.nodes (fun x => (F x).L.tag)
    (h.info Cursor.w (Runs.input c).fst (i := fun u => u.item) (Runs.item _ _ _)).2.1
  have hh : Scan e (fun x => (F x).L.edges.map (F x).L.tag)
      (fun _ => ⇑(Function.Embedding.refl ℤ)) := ht.records
  apply ((sortInts e).sorted (Scan.toSet hh)).congr
  intro x
  simp only [Layers.tags,List.toFinset_map]
  exact List.map_id _

def Flow.band (P : Flow A) (g : P.Table) (s t : Option P.E) (n : ℤ)
    (hl : 0 ≤ lo P.D.X n) := Slots.Trial.band P.T (P.L.program s t n (P.L.price g)) hl

theorem HasFlow.band (h : HasFlow e F) (hg : HasStore e F g)
    (hs : HasEnd e F s) (ht : HasEnd e F t) (hn : Runs e n)
    (hl : ∀ x, 0 ≤ lo (F x).D.X (n x)) :
    HasResult e (fun x => (F x).D) (fun x => (F x).key)
      (fun x => (F x).band (g x) (s x) (t x) (n x) (hl x)) :=
  (h.program hg hs ht hn).band hn hl

attribute [local irreducible] Slots.Trial.band Layers.fill

theorem HasFlow.entry (h : HasFlow e F) (hg : HasStore e F g)
    (hSafe : ∀ x, ∃ r, (F x).L.Safe r (g x)) (hs : HasEnd e F s) (ht : HasEnd e F t)
    (hn : Runs e n) (hl : ∀ x, 0 ≤ lo (F x).D.X (n x)) :
    HasSomeSol e F (fun x => (F x).L.next (n x) (hl x) (g x) (s x) (t x)) := by
  let u := fun x => (F x).band (g x) (s x) (t x) (n x) (hl x)
  have hu := h.band hg hs ht hn hl
  have hc : HasNodes e F (fun x => (u x).marks) := hu.fst
  have hv := h.fill hg hSafe hs ht hc
  have ha : HasAnswer e (fun x => (F x).D) (fun x =>
    (Layers.fill (g x) (s x) (t x) (u x).marks).body) := hv.snd
  have hb : HasAnswer e (fun x => (F x).D) (fun x => (u x).body) := hu.snd
  have he := hv.fst.pair (join h.timed.data ha hb)
  have hp := (h.program hg hs ht hn).score (u := u) hu
  apply (((Runs.const 0).le hp).branch he.single (.const [])).congr
  intro x
  simp only [u,Flow.band,Layers.next]
  split <;> rename_i hh <;> simp only [hh,ite_true,ite_false] <;> rfl

end Low

end SAP.Runtime
