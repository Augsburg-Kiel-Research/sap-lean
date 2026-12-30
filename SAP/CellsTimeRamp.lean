/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionPlaces
public import SAP.CostMax
public import SAP.CellsPositionPlans

@[expose] public section

/-! Evaluating a piecewise linear ramp by taking the maximum over its finite family of tents. -/
namespace SAP.Runtime
open Cells


open Position
open Quantitative.Cutoff (e)
variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {z : Ω → R} {D : Ω → Source} {V : Ω → Plan}
    {L : Ω → List ℚ} {q p : Ω → ℚ}

private theorem list_max (l : List ℚ) (s : Finset ℚ) (h : l.toFinset = s)
    (hs : s.Nonempty) : s.max' hs ∈ l.argmax id := by
  cases he : l.argmax id with
  | none =>
    rw [List.argmax_eq_none] at he
    simp [← h,he] at hs
  | some m =>
    have hm : m ∈ l.argmax id := he
    have le : m ≤ s.max' hs :=
      Finset.le_max' _ _ (by rw [← h,List.mem_toFinset]; exact List.argmax_mem hm)
    have ge : s.max' hs ≤ m :=
      List.le_of_mem_argmax (by rw [← List.mem_toFinset,h]; exact Finset.max'_mem _ _) hm
    exact (le.antisymm ge) ▸ Option.mem_def.mpr rfl

theorem Runs.rampBend (h : Runs z q) (ha : Runs z (fun x => (V x).α))
    (hl : Runs z L) (hs : ∀ x, (L x).toFinset = (V x).scales) :
    Runs z (fun x => (V x).bend (q x)) := by
  have slope := ((Runs.const e).mul ha).div (.const 32)
  have f := ((Runs.const 1).add slope).mul h
  have g := (Runs.const e).add slope
  have hh := (Runs.const (1-3*e)).mul h
  have tent : Runs z (fun x => (L x).map fun t => (V x).tent t (q x)) := by
    apply hl.select
    exact (f.capture.sub (g.capture.mul ((ha.capture.mul Runs.slot).div (.const 2)))).min
      (hh.capture.add ((Runs.const (6*e)).mul Runs.slot))
  have menu := ((Runs.const (1-e)).mul h).cons tent
  apply Scan.argmax menu.records (fun _ => id) Runs.slot (fun x => (V x).bend (q x))
  intro x
  apply list_max _ _ _ (Finset.insert_nonempty _ _)
  ext t
  simp [← hs]

structure HasPlan (z : Ω → R) (V : Ω → Plan) : Prop where
  edge : Runs z (fun x => (V x).edge)
  bendAt : ∀ {Γ : Type 1} {A : Type} [Code A] (p : Γ → Ω) {r : Γ → A},
    Runs r (fun x => z (p x)) →
    ∀ {q : Γ → ℚ}, Runs r q → Runs r (fun x => (V (p x)).bend (q x))

theorem HasPlan.bend (h : HasPlan z V) (hq : Runs z q) :
    Runs z (fun x => (V x).bend (q x)) := h.bendAt id (Runs.input _) hq

theorem HasPlan.base (h : HasPlan z V) (p : Γ → Ω) {r : Γ → S}
    (k : Runs r (fun x => z (p x))) : HasPlan r (fun x => V (p x)) where
  edge := h.edge.base (p := p) k
  bendAt d _ hd _ hq := h.bendAt (p ∘ d) (k.base (p := d) hd) hq

theorem HasPlan.capture (h : HasPlan z V) {I : Ω → Type} {v : ∀ x, List (I x)}
    {a : ∀ x, I x → A} :
    HasPlan (read v z a) (fun u => V u.w) :=
  h.base Cursor.w (Runs.input _).fst

end SAP.Runtime
