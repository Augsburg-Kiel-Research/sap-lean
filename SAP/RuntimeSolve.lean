/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeLegal

@[expose] public section

/-! # Combining dissection rows in polynomial time -/
namespace SAP.Runtime
open Dissection
set_option synthInstance.maxSize 512
variable {Ω : Type 1} {R A : Type} [Code R] [Code A] [DecidableEq A]
    {e : Ω → R} {P : Ω → Stock A}
    {s t : ∀ x, Region (P x).I} {r : ∀ x, Rule (P x).I}
    {l : ∀ x, List (Region (P x).I)} {ps : ∀ x, Proposals (P x).I}


variable {row : ∀ x, Dissection.Row (P x).I}

private theorem lookup_eq (T : Stock A) (v : Dissection.Row T.I) (a : Region T.I) :
    ((v.map T.line).lookup (T.region a)).getD [] = T.region (Dissection.read v a) := by
  induction v with
  | nil => simp [Dissection.read, Stock.region]
  | cons b u ih =>
    rcases b with ⟨b,t⟩
    change (((T.region b,T.region t)::u.map T.line).lookup (T.region a)).getD [] = _
    by_cases h : a = b
    · subst a
      simp [Dissection.read]
    · have h' : (T.region a == T.region b) = false := by simp [h]
      simp [Dissection.read, List.lookup_cons,h',beq_eq_false_iff_ne.mpr h] at ih ⊢
      exact ih

theorem HasRow.read (h : HasRow e P row) (k : HasRegion e P s) :
    HasRegion e P (fun x => Dissection.read (row x) (s x)) :=
  ((Runs.lookup h k).getD (.const [])).congr fun _ => lookup_eq _ _ _

theorem HasRule.join (h : HasRule e P r) (g : HasRow e P row) :
    HasRegion e P (fun x => join (r x) (Dissection.read (row x))) := by
  let c := setRead (fun x => (r x).children) e (fun x => (P x).region)
  have hb : HasRegion c (fun u => P u.w) (fun u => u.item) := HasSet.item
  have hr : HasRow c (fun u => P u.w) (fun u => row u.w) := g.capture
  apply HasSet.union h.fixed
  apply HasSet.biUnion h.children
  exact hr.read hb

omit [DecidableEq A] in
theorem HasRegions.best (h : HasRegions e P l) :
    HasRegion e P (fun x => Dissection.best (P x).C.weight (l x)) := by
  let state := fun x (u : List (Region (P x).I)) =>
    (P x).region (Dissection.best (P x).C.weight u.reverse)
  let ls := fun x => (l x).reverse
  let ctx := stepInput ls e (fun x => (P x).region) state
  let Q := fun t : Tick ls => P t.w
  have step : Runs ctx (fun t => state t.w (t.seen ++ [t.item])) := by
    have old : HasRegion ctx Q (fun t => Dissection.best (Q t).C.weight t.seen.reverse) :=
      (Runs.input ctx).fst.snd
    have cur : HasRegion ctx Q (fun t => t.item) := (Runs.input ctx).snd
    apply ((old.weight.le cur.weight).branch cur old).congr
    intro t
    simp [state,Q,Dissection.best,Stock.region]
    split <;> rfl
  have emp : HasRegion e P (fun _ => ∅) := HasSet.empty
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
    simp [state,Stock.region]

theorem HasRow.step (h : HasRow e P row) (k : HasRegion e P s)
    (g : HasRegions e P l) (f : HasOffers e P ps) :
    HasRegion e P (fun x => step (P x).C.weight (compile (P x).C.ok (l x) (ps x))
      (row x) (s x)) := by
  let rules := fun x => compile (P x).C.ok (l x) (ps x) (s x)
  let c := Runtime.read rules e (fun x => (P x).rule)
  have hr : HasRule c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have ht : HasRow c (fun u => P u.w) (fun u => row u.w) := h.capture
  apply HasRegions.best
  apply Scan.cons _ (h.read k)
  apply Scan.mapTo (f.compile k g)
  exact hr.join ht

end SAP.Runtime
