/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostStages

@[expose] public section

/-! Discard auxiliary labels by taking a prefix of each output table. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative.Path.Slots
open scoped Low

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {t : ∀ x, Fin (m x)}
    {j : ∀ x, Label (D x).Label (m x)}

theorem HasSchedule.restoreTab (h : HasSchedule e D T)
    {f : ∀ x, Label (D x).Label (m x) → A}
    (hf : HasTab e (fun x => (D x).expanded (T x)) f) :
    HasTab e D (fun x i => f x (Quantitative.Path.Slots.orig i)) := by
  apply (hf.take h.data.num).congr
  intro x
  simp only [Source.tab,Source.expanded,Source.longer,List.map_append,List.map_map,Function.comp_def]
  exact List.take_left' (by simp)

theorem HasSchedule.project (h : HasSchedule e D T)
    {k : Ω → ℕ} {u : ∀ x, Label (D x).Label (m x) → Option (Fin (k x))}
    {a : ∀ x, Label (D x).Label (m x) → ℚ}
    (ha : HasAnswer e (fun x => (D x).expanded (T x)) (fun x => ⟨assigned (u x),a x⟩)) :
    HasAnswer e D (fun x => ⟨assigned (back (u x)),fun i => a x (Quantitative.Path.Slots.orig i)⟩) := by
  have hh := h.restoreTab (f := fun x j => (decide (j ∈ assigned (u x)),a x j)) ha
  apply hh.congr
  intro x
  apply List.map_congr_left
  intro i _
  refine Prod.ext ?_ rfl
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,assigned_iff,back]

end SAP.Runtime
