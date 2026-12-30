/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTrialsMarks

@[expose] public section

/-! The marked small-task trial on a dyadic level. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 512
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {E : Ω → Type} [∀ x, DecidableEq (E x)] {a : ∀ x, E x ↪ A}
    {P : ∀ x, Slots.Trial (D x).Label (E x) (m x)} {n : Ω → ℤ}
    {u : ∀ x, Slots.Result (D x).Label (E x)}

open Rows.Bands

theorem HasTrial.tiny [DecidableEq A] (h : HasTrial e D T a P) (hn : Runs e n)
    (hl : ∀ x, 0 ≤ lo (D x).X (n x)) :
    HasResult e D a (fun x => Slots.Trial.tinyTrial (T x) (P x) (hl x)) := by
  let l := fun x (_ : Fin 1) => lo (D x).X (n x)
  let w := fun x (_ : Fin 1) => size (n x)
  have lh : HasColumns e l :=
    (Runs.const 1).columns _ (h.times.data.capacity.sub hn.pow2).capture
  have wh : HasColumns e w := (Runs.const 1).columns _ (hn.pow2.div (.const 2)).capture
  let sheet := fun x => marked (D := D x) (T x) (a x) (P x) 1 (l x) (w x)
  let bounds := fun x => Slots.Trial.small_board (T x) (hl x)
  let v := fun x => (sheet x).M.solve (sheet x).B (bounds x) (ε/32)
    (by norm_num [ε]) (by norm_num [ε])
  have hg : HasMarkResult e sheet v := (h.marks 1 lh wh).solve bounds _ _ _
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hc : HasSchedule c (fun u => D u.w) (fun u => T u.w) := h.times.capture
  have ha : HasAnswer c (fun u => (D u.w).expanded (T u.w))
      (fun u => ⟨assigned (v u.w).cell,(v u.w).addr⟩) := hg.selection.capture
  apply Runs.pair hg.marks
  apply h.times.data.tab
  apply (ha.entry (hc.orig HasJobs.item)).congr
  intro u
  simp only [Slots.Trial.tinyTrial,Slots.Trial.solve,Slots.Trial.project,assigned_iff,Slots.back]
  rfl

end Low

end SAP.Runtime
