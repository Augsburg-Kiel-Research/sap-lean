/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPriceMarks
public import SAP.CostPriceRead
public import SAP.CellsTimeBundleSolve

@[expose] public section

/-! Evaluating a price entry and composing it with the higher-scale table. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative Quantitative.Price
open Quantitative.Price.Layer (size)
variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {p r : Ω → ℚ} {t : ℕ}
    {l u : Ω → ℕ} {H : ∀ x, Tiny.Layer.Table (D x).Label}

theorem HasSchedule.priceEntry (h : HasSchedule e D T) (hr : Runs e r)
    (hp : Runs e p) (t : ℕ) (hl : Runs e l) (hu : Runs e u) (ht : HasEntries e D H)
    (pos : ∀ x, 0 < p x) (ok : ∀ x, 2*(4*K*p x) ≤ (D x).X.capacity) :
    HasAnswer e D (fun x => Layer.entry (T x) (r x) (p x) t (l x) (u x) (H x)
      (pos x) (ok x)) := by
  let z := fun x => Layer.solve (T x) (r x) (p x) t (pos x) (ok x) (l x) (u x) (H x)
  have hc := (h.priceBundles hr hp t hl hu ht).joint
    (fun x => Layer.geometry (T x) t (pos x) (ok x))
    Cutoff.η (by norm_num [Cutoff.η,Cutoff.e,Cutoff.n]) (by norm_num [Cutoff.η,Cutoff.e,Cutoff.n])
  have hs : HasPositionTokens e D (fun x => (z x).route) := hc.marks
  have hb := h.data.pricePacking (b := z) hp hc.selection hc.bundle
  exact (h.positionWeave ht hl hu hs).combine hb h.data

theorem HasSchedule.priceStep (h : HasSchedule e D T) (hr : Runs e r)
    (hp : Runs e p) (t : ℕ) (ht : HasEntries e D H)
    (pos : ∀ x, 0 < p x) (ok : ∀ x, 2*(4*K*p x) ≤ (D x).X.capacity) :
    HasEntries e D (fun x => Layer.step (T x) (r x) (p x) t (pos x) (ok x) (H x)) := by
  constructor
  intro Γ S _ q d he l u hl hu
  exact (h.base q he).priceEntry (hr.base (p := q) he) (hp.base (p := q) he) t
    hl hu (ht.base q he) (fun x => pos _) (fun x => ok _)

end SAP.Runtime
