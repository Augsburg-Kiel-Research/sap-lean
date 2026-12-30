/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedFill
public import SAP.CellsTimeMixedBudget

@[expose] public section

/-! Computing the mixed interval table from highest rank to lowest. -/
namespace SAP.Runtime
open Cells


open Mixed Mixed.Controls Cells.Levels
open scoped Low
set_option synthInstance.maxSize 1024

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MixedCase} {g : Ω → ℤ}
    {s t : ∀ x, (P x).State} {u : ∀ x, Fin (P x).m}
    {b : ∀ x, (P x).Arc} {f : ∀ x, (P x).Frame}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).Item}
    {d : Ω → Bool} {z : ∀ x, Option (P x).Item}
    {es : ∀ x, List (P x).Arc}
    {r : ∀ x, (P x).Row} {rs : ∀ x, List (P x).Row}

theorem HasMixed.records (h : HasMixed e P) :
    HasMixRows e P (fun x => (P x).C.records (P x).T (P x).small (P x).a) := by
  let l := fun x => (P x).ranks.reverse
  let st := fun x (gs : List ℤ) => ((P x).cache gs.reverse).map (P x).saved
  let c := stepInput l e (fun _ i => i) st
  have hc : HasMixed c (fun y => P y.w) := h.base Tick.w (Runs.input c).fst.fst
  have hh : HasMixRows c (fun y => P y.w) (fun y => (P y.w).cache y.seen.reverse) :=
    (Runs.input c).fst.snd
  have hn : Runs c (fun y => st y.w (y.seen ++ [y.item])) := by
    have hg : Runs c (fun y => y.item) := (Runs.input c).snd
    apply (hc.fill hg hh).congr
    intro y
    simp only [st,List.reverse_append,List.reverse_singleton,List.singleton_append]
    rfl
  obtain ⟨k,d,rate⟩ := fill_rate
  have hl : Runs e l := h.ranks.reverse
  apply (Scan.fold hl.records st (.const []) hn (h.tableSize k d).bound ?_).congr
  · intro x
    simp only [st,l,List.reverse_reverse]
    rfl
  · intro x gs hp
    apply (P x).table_bits rate
    intro i hi
    exact List.mem_reverse.mp (hp.subset (List.mem_reverse.mp hi))

end SAP.Runtime
