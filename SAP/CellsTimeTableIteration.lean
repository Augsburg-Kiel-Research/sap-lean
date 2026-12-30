/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeAdvance

@[expose] public section

/-! Bounded iteration on interval tables with idempotent caches. -/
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


theorem HasSchedule.evaluateTable (h : HasSchedule e D T) (ht : HasEntries e D H)
    (J : ∀ x, ℕ → Layer.Table (D x).Label)
    (L b : Ω → ℕ) (hl : Runs e L) (hb : Runs e b)
    (hi : ∀ x, J x 0 = Layer.cache (m x) (H x))
    (hf : ∀ x i, Layer.cache (m x) (J x i) = J x i)
    (hc : ∀ x i, i ≤ L x → bits ((D x).matrix (m x) (J x i)) ≤ b x)
    (step : ∀ {Γ : Type 1} {A : Type} [Code A] (p : Γ → Ω) {z : Γ → A},
      Runs z (fun x => e (p x)) →
      ∀ {i : Γ → ℕ}, Runs z i →
      HasMatrix z (fun x => D (p x)) (fun x => m (p x)) (fun x => J (p x) (i x)) →
        HasMatrix z (fun x => D (p x)) (fun x => m (p x)) (fun x => J (p x) (i x+1))) :
    HasEntries e D (fun x => J x (L x)) := by
  let state := fun x i => (D x).matrix (m x) (J x i)
  let ctx := iterInput e L state
  have hn : Runs ctx (fun u => state u.w (u.i+1)) :=
    step Lap.w (Runs.input ctx).fst.fst (Runs.num (a := state)) Runs.prev
  have init : Runs e (fun x => state x 0) := by
    apply (((ht.matrix h.times).cache h.data).matrix h.times).congr
    intro x
    simp only [state,hi]
  have result : HasMatrix e D m (fun x => J x (L x)) :=
    hl.iter state init hn hb.bound hc
  exact result.entries h.data (fun x => hf x (L x))

end SAP.Runtime
