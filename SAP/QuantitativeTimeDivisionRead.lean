/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeDivision

@[expose] public section

/-! Reading a dissection row and maximizing a linear objective over finite regions. -/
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

private theorem lookup_eq (T : Division A) (v : Dissection.Row T.I) (a : Region T.I) :
    ((v.map T.line).lookup (T.region a)).getD [] = T.region (Dissection.read v a) := by
  induction v with
  | nil => simp [Dissection.read, Division.region]
  | cons b u ih =>
    rcases b with ⟨b,t⟩
    change (((T.region b,T.region t)::u.map T.line).lookup (T.region a)).getD [] = _
    by_cases h : a = b
    · subst a
      simp [Dissection.read]
    · have h' : (T.region a == T.region b) = false := by simp [h]
      simp [Dissection.read, List.lookup_cons,h',beq_eq_false_iff_ne.mpr h] at ih ⊢
      exact ih

theorem RowOf.read (h : RowOf e P row) (k : RegionOf e P s) :
    RegionOf e P (fun x => Dissection.read (row x) (s x)) :=
  ((Runs.lookup h k).getD (.const [])).congr fun _ => lookup_eq _ _ _

theorem HasSplit.join (h : HasSplit e P r) (g : RowOf e P row) :
    RegionOf e P (fun x => join (r x) (Dissection.read (row x))) := by
  let c := setRead (fun x => (r x).children) e (fun x => (P x).region)
  have hb : RegionOf c (fun u => P u.w) (fun u => u.item) := HasSet.item
  have hr : RowOf c (fun u => P u.w) (fun u => row u.w) := g.capture
  apply HasSet.union h.fixed
  apply HasSet.biUnion h.children
  exact hr.read hb

omit [DecidableEq A] in
theorem Regions.best (h : Regions e P l) :
    RegionOf e P (fun x => Dissection.best (P x).w (l x)) := by
  let state := fun x (u : List (Region (P x).I)) =>
    (P x).region (Dissection.best (P x).w u.reverse)
  let ls := fun x => (l x).reverse
  let ctx := stepInput ls e (fun x => (P x).region) state
  let Q := fun t : Tick ls => P t.w
  have step : Runs ctx (fun t => state t.w (t.seen ++ [t.item])) := by
    have old : RegionOf ctx Q (fun t => Dissection.best (Q t).w t.seen.reverse) :=
      (Runs.input ctx).fst.snd
    have cur : RegionOf ctx Q (fun t => t.item) := (Runs.input ctx).snd
    apply ((old.weight.le cur.weight).branch cur old).congr
    intro t
    simp [state,Q,Dissection.best,Division.region]
    split <;> rfl
  have emp : RegionOf e P (fun _ => ∅) := HasSet.empty
  have size := emp.size.add h.size
  refine (Scan.fold (Scan.reverse h) state emp step size ?_).congr ?_
  · intro x u hu
    unfold state
    apply best_property (P := fun v => bits ((P x).region v) ≤ _)
    · exact Nat.le_add_right _ _
    · intro a ha
      have hmem : a ∈ l x := List.mem_reverse.mp (hu.subset (List.mem_reverse.mp ha))
      exact (bits_mem (List.mem_map_of_mem hmem (f := (P x).region))).trans
        (Nat.le_add_left _ _)
  · intro x
    simp [state,Division.region]


end Split

end SAP.Runtime
