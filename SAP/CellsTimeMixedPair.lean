/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedItem

@[expose] public section

/-! Controller consistency tests at a common slot. -/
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

theorem HasMixFrame.both (h : HasMixFrame e P f) (p : ∀ x, Bool → (P x).Item → Prop)
    [∀ x d, DecidablePred (p x d)]
    {dec : ∀ x, Decidable (∀ d, ∀ j ∈ f x d, p x d j)}
    (a : ∀ d : Bool, Runs (read (fun x => (f x d).toList) e (fun x => (P x).item))
      (fun u => decide (p u.w d u.item))) :
    Runs e (fun x => @decide (∀ d, ∀ j ∈ f x d, p x d j) (dec x)) := by
  have hh (d : Bool) := Scan.forallMem (h.pick (.const d)) (fun x => p x d) (a d)
  apply ((hh false).and (hh true)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [Bool.forall_bool]

theorem HasMixFrame.present (h : HasMixFrame e P f) (hi : HasJob e (fun x => (P x).D) i) :
    Runs e (fun x => decide ((P x).C.present (f x) (i x))) := by
  have hn : Runs e (fun x => decide (∀ d, ∀ j ∈ f x d, j.1 ≠ i x)) := by
    apply h.both
    intro d
    let r := read (fun x => (f x d).toList) e (fun x => (P x).item)
    have hj : HasMixItem r (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
    exact (hj.job.eq hi.capture).compl
  apply hn.compl.congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [Controls.present,MixedCase.C,Menu.controls]

theorem HasMixItem.separated {q : ∀ x, (P x).Item} {d' : Ω → Bool}
    (h : HasMixItem e P j) (hq : HasMixItem e P q) (hp : HasMixed e P)
    (hd : Runs e d) (ht : Runs e d') :
    Runs e (fun x => decide (if (P x).C.label (j x) = (P x).C.label (q x) then
      (P x).C.address (d x) (j x) = (P x).C.address (d' x) (q x)
      else (P x).C.address (d x) (j x) + (P x).D.X.height ((P x).C.label (j x)) ≤
        (P x).C.address (d' x) (q x) ∨ (P x).C.address (d' x) (q x) +
        (P x).D.X.height ((P x).C.label (q x)) ≤ (P x).C.address (d x) (j x))) := by
  have u := h.address hp hd
  have v := hq.address hp ht
  apply ((h.job.eq hq.job).branch (u.equal v)
    (((u.add h.job.height).le v).disj ((v.add hq.job.height).le u))).congr
  intro x
  change _ = decide (if (j x).1 = (q x).1 then _ else _)
  split <;> rfl

theorem HasMixed.here (h : HasMixed e P) (hi : HasJob e (fun x => (P x).D) i)
    {t : Ω → ℕ} (ht : Runs e t) :
    Runs e (fun x => decide (Quantitative.Path.Sweep.Here (P x).T (i x) (t x))) :=
  ((h.schedule.first.apply hi).leN ht).conj (ht.leN (h.schedule.last.apply hi))

end SAP.Runtime
