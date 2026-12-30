/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostStages
public import SAP.CostSum

@[expose] public section

/-! Distinguish a real job from the auxiliary job attached to a slot. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative.Path.Slots
open scoped Low

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {t : ∀ x, Fin (m x)}
    {j : ∀ x, Label (D x).Label (m x)}

def tickKey (m : ℕ) : Fin m ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

theorem HasSchedule.who (h : HasSchedule e D T)
    (hj : HasJob e (fun x => (D x).expanded (T x)) j) :
    HasSum e (fun x => (D x).key) (fun x => tickKey (m x)) (fun x => ofLex (j x)) := by
  let f := fun x (a : Label (D x).Label (m x)) =>
    disjKey (D x).key (tickKey (m x)) (ofLex a)
  have hi : HasTab e D (fun x i => f x (Quantitative.Path.Slots.orig i)) := by
    apply h.data.tab
    exact (Runs.item _ _ _).single.pair (Runs.const [])
  have ht : HasColumns e (fun x t => f x (Quantitative.Path.Slots.point t)) := by
    apply h.times.columns
    exact (Runs.const []).pair (Runs.item _ _ _).single
  exact (h.expandTab f hi ht).apply hj

end SAP.Runtime
