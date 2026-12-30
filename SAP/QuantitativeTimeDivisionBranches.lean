/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeDivisionRead

@[expose] public section

/-! The branches and immediate successor value of each region. -/
namespace SAP.Runtime
open Finset

open Quantitative Dissection
namespace Split
set_option synthInstance.maxSize 512
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {P : Ω → Division A}
    {s t : ∀ x, Region (P x).I} {r : ∀ x, Rule (P x).I}
    {l : ∀ x, List (Region (P x).I)} {row : ∀ x, Dissection.Row (P x).I}
    {i j : ∀ x, (P x).I}
variable [DecidableEq A]

theorem CanSplit.rule (h : CanSplit e P) (hs : RegionOf e P s) (hi : HasEntry e P i) :
    HasSplit e P (fun x => (P x).sep.split (s x) (i x)) := by
  let c := setRead s e (fun x => (P x).entry)
  have hc : HasEntry c (fun u => P u.w) (fun u => i u.w) := hi.capture
  have hj : HasEntry c (fun u => P u.w) (fun u => u.item) := HasSet.item
  obtain ⟨hl,hr⟩ := h.cmp Cursor.w (Runs.input c).fst hc hj
  have left := HasSet.filter hs (fun x => (P x).sep.before (i x)) hl
  have right := HasSet.filter hs (fun x => (P x).sep.after (i x)) hr
  change Runs _ (fun x => ((P x).region {i x},pack (P x).region
    {(s x).filter ((P x).sep.before (i x)),(s x).filter ((P x).sep.after (i x))}))
  refine Runs.pair (HasSet.insert (i := i) HasSet.empty hi) ?_
  exact HasSet.insert (HasSet.insert HasSet.empty right) left

theorem CanSplit.branches (h : CanSplit e P) (hs : RegionOf e P s) :
    Scan e (fun x => (P x).sep.branches (s x)) (fun x => (P x).rule) := by
  let c := Runtime.read (fun x => (s x).sort (· ≤ ·)) e (fun x => (P x).entry)
  have hh : CanSplit c (fun u => P u.w) := h.capture
  have hi : HasEntry c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  apply Scan.mapTo (Sorts.sorted h.sorted hs)
  exact hh.rule hs.capture hi

theorem CanSplit.step (h : CanSplit e P) (hr : RowOf e P row) (hs : RegionOf e P s) :
    RegionOf e P (fun x => Dissection.step (P x).w (P x).sep.branches (row x) (s x)) := by
  let c := Runtime.read (fun x => (P x).sep.branches (s x)) e (fun x => (P x).rule)
  have hu : HasSplit c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have ht : RowOf c (fun u => P u.w) (fun u => row u.w) := hr.capture
  apply Regions.best
  apply Scan.cons _ (hr.read hs)
  apply Scan.mapTo (h.branches hs)
  exact hu.join ht

end Split

end SAP.Runtime
