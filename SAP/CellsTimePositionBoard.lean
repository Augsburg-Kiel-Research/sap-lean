/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionWeave
public import SAP.CellsTimeRamp

@[expose] public section

/-! Cell coordinates after bending, and the original coordinates used for testing marks. -/
namespace SAP.Runtime
open Cells


open Position

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {H : ∀ x, Tiny.Layer.Table (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}
    {j : ∀ x, Layer.Mark (D x).Label} {js : ∀ x, List (Layer.Mark (D x).Label)}
    {v w : ∀ x, Option (Layer.Mark (D x).Label)}
    {V : Ω → Plan} {p : Ω → Place} {U : Ω → Span}

theorem HasPositionPlace.lo (h : HasPositionPlace e p) (hv : HasPlan e V)
    {C : Ω → ℚ} (hc : Runs e C) :
    Runs e (fun x => (V x).lo (C x) (p x)) :=
  h.fst.test.branch (hc.sub (hv.bend h.right)) (hv.bend h.left)

theorem HasPositionPlace.actual (h : HasPositionPlace e p) (hv : HasPlan e V) :
    Runs e (fun x => (V x).width (p x)) :=
  (hv.bend h.right).sub (hv.bend h.left)

theorem HasSchedule.positionBoard (h : HasSchedule e D T) (hp : HasPositionPalette e r a g)
    (hv : HasPlan e V) (K : ℕ) (hk : ∀ x, (palette (r x) (a x) (g x)).card = K) :
    HasBoard e D (fun x => Layer.board (T x) (r x) (a x) (g x) (V x)) := by
  let v := fun x => List.finRange (palette (r x) (a x) (g x)).card
  let ctx := read v e (fun _ i => i.val)
  have hq : HasPositionPalette ctx (fun u => r u.w) (fun u => a u.w) (fun u => g u.w) := hp.capture
  have hc : Runs ctx (fun u => u.item.val) := Runs.item _ _ _
  have hc' := hq.get (c := fun u : Cursor v => u.item) hc
  refine ⟨h.data,h.times,⟨K,hk⟩,h.ids,h.first,h.last,?_,?_⟩
  · apply hp.count.columns
    exact hc'.lo hv.capture h.data.capacity.capture
  · apply hp.count.columns
    exact hc'.actual hv.capture

theorem HasPositionToken.openAt (h : HasPositionToken e D j) (hd : HasInput e D) {p : Ω → Place}
    (hp : HasPositionPlace e p) :
    Runs e (fun x => decide (Position.grid.right (p x).2 ≤ Layer.side (D x).X (j x) (p x).1)) := by
  have b := h.bottom hd
  exact hp.right.le (hp.fst.test.branch ((h.job.room hd).sub b) b)

theorem HasPositionToken.permissions (h : HasPositionToken e D j) (hd : HasInput e D)
    (hp : HasPositionPalette e r a g) :
    HasColumns e (fun x c => decide (Position.grid.right (Layer.index (r x) (a x) (g x) c).val.2 ≤
      Layer.side (D x).X (j x) (Layer.index (r x) (a x) (g x) c).val.1)) := by
  let v := fun x => List.finRange (palette (r x) (a x) (g x)).card
  let ctx := read v e (fun _ i => i.val)
  have hq : HasPositionPalette ctx (fun u => r u.w) (fun u => a u.w) (fun u => g u.w) := hp.capture
  have hc : Runs ctx (fun u => u.item.val) := Runs.item _ _ _
  have hv := hq.get (c := fun u : Cursor v => u.item) hc
  have hj : HasPositionToken ctx (fun u => D u.w) (fun u => j u.w) := h.capture
  apply hp.count.columns
  exact hj.openAt hd.capture hv


end SAP.Runtime
