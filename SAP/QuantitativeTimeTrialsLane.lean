/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTrialsTiny
public import SAP.QuantitativeTimeTrialsScore
public import SAP.CellsTimeBundle

@[expose] public section

/-! Encoding the explicit-lane alternatives of each marked trial. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 512
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {E : Ω → Type} {a : ∀ x, E x ↪ A}
    {P : ∀ x, Slots.Trial (D x).Label (E x) (m x)} {n : Ω → ℤ}
    {u : ∀ x, Slots.Result (D x).Label (E x)}

open Slots.Trial
variable {l w : Ω → ℚ}

theorem HasTrial.filterLane (h : HasTrial e D T a P) (hw : Runs e w) :
    HasTrial e D T a (fun x => Slots.Trial.filterLane (D x).X (P x) (w x)) := by
  refine ⟨h.times,h.choices,?_,h.info,h.gap⟩
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hc : HasTrial c (fun u => D u.w) (fun u => T u.w)
      (fun u => a u.w) (fun u => P u.w) := h.capture
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  exact h.times.data.tab _ ((hc.permit.apply hi).and
    (((hw.capture.div (.const 2)).lt hi.height).conj (hi.height.le hw.capture)))

variable [∀ x, DecidableEq (E x)]

abbrev lanes {D : Source} {m : ℕ} {E : Type} [DecidableEq E] (T : Schedule D.X m)
    (a : E ↪ A) (P : Slots.Trial D.Label E m) (k : ℕ) (l w : ℚ) : BundleSheet A ℕ where
  toMarkSheet := marked (D := D) T a (filterLane D.X P w) k
    (position k l w) (fun _ => w/2)
  α := Fin k
  key := tickKey k
  bundles := Slots.Trial.bundles D.Label m k

theorem HasTrial.lanes (h : HasTrial e D T a P) (k : ℕ) (hl : Runs e l) (hw : Runs e w) :
    HasBundles e (fun x => Low.lanes (D := D x) (T x) (a x) (P x) k (l x) (w x)) := by
  have hp : HasColumns e (fun x => position k (l x) (w x)) := by
    let c := read (fun _ : Ω => List.finRange k) e (fun _ i => i.val)
    have hi : Runs c (fun u => u.item.val) := Runs.item _ _ _
    exact (Runs.const k).columns _ (hl.capture.add (hi.cast.mul hw.capture))
  have hs : HasColumns e (fun x (_ : Fin k) => w x/2) :=
    (Runs.const k).columns _ (hw.div (.const 2)).capture
  refine ⟨(h.filterLane hw).marks k hp hs,?_,?_⟩
  · intro Γ B _ q z hz i hi
    exact (Runs.const k).finRange
  · intro Γ B _ q z hz i hi j hj
    let c := read (fun _ : Γ => List.finRange k) z (fun _ i => i.val)
    have hi : Runs c (fun u => u.item.val) := Runs.item _ _ _
    have hj' : Runs z (fun x => (j x).val) := hj
    apply (Runs.const k).columns
    apply (hj'.capture.equal hi).congr
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [Slots.Trial.bundles,decide_eq_true_eq]
    exact Fin.val_injective.eq_iff

end Low

end SAP.Runtime
