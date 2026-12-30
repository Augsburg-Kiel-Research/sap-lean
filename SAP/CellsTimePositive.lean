/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeTableIteration

@[expose] public section

/-! The full table of positive marks in polynomial bit time. -/
namespace SAP.Runtime
open Cells



open Tiny

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {H : ∀ x, Layer.Table (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}
    {j : ∀ x, Layer.Mark (D x).Label} {js : ∀ x, List (Layer.Mark (D x).Label)}
    {v w : ∀ x, Option (Layer.Mark (D x).Label)}

theorem HasSchedule.positive (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (ht : HasEntries e D H) (ok : ∀ x, 2*r x < (D x).X.capacity) :
    HasEntries e D (fun x => Layer.positiveTable (T x) (r x) (ok x) (a x) (H x)) := by
  obtain ⟨c,b,rate⟩ := fill_rate
  have size := h.data.tableSize h.times (h.cap hr ha ht c b)
  let J := fun x => (D x).current (T x) (r x) (ok x) (a x) (H x)
  have he : (fun x => J x ((D x).depth (T x) (a x))) =
      (fun x => Layer.positiveTable (T x) (r x) (ok x) (a x) (H x)) :=
    funext fun x => (D x).complete (T x) (r x) (ok x) (a x) (H x)
  rw [← he]
  apply h.evaluateTable ht J _ _ (h.depth ha) size
  · exact fun x => (D x).initial (T x) (r x) (ok x) (a x) (H x)
  · exact fun x => (D x).fixed (T x) (r x) (ok x) (a x) (H x)
  · exact fun x => (D x).live_bits (T x) (r x) (ok x) (a x) (H x) rate
  · intro Γ A _ p z k i hi hm
    exact (h.base p k).advanceTable (H := fun y => H (p y)) (fun y => ok (p y))
      (hr.base (p := p) k) (ha.base (p := p) k) hi hm

end SAP.Runtime
