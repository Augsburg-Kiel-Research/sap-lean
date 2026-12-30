/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsArrivalSlot
public import SAP.CellsChainsOutput

@[expose] public section

/-! Passing arrival records through padded time ranges and prescribed replacement chains. -/
namespace SAP.Cells
namespace Arrival
open SlotGraph Quantitative.Path.Slots Quantitative.Path.Sweep

variable {ι σ E ν : Type} {X : Instance ι} {m k : ℕ}
    (T : Schedule X m) (P : SlotGraph ι σ E m k 0) (B : Arrival ι E ν k)

def lift {F : Type} (f : F → Option E) : Arrival ι F (Option ν) k where
  states := none :: B.states.map some
  covered s := by cases s <;> simp [B.covered]
  observe e := (f e).map B.observe
  allow i x c := x.elim true (fun r => B.allow i r c)

def window : Arrival ι (Window.Arc σ E m) (Option ν) k := B.lift Sum.getRight?

theorem on_window (ts : List (Fin m)) (i : ι) (c : Fin k)
    (es : List (Window.Arc σ E m)) :
    B.window.permits T (Window.graph T P ts) i c es ↔
      Window.Inside T ts i ∧ B.permits T P i c (Window.read es) := by
  let G := Window.graph T P ts
  have hw : (∀ e ∈ es, (G.time e).val = T.first i → (B.window (σ := σ) (m := m)).allow i (B.window.observe e) c) ↔
      ∀ e ∈ Window.read es, (P.time e).val = T.first i → B.allow i (B.observe e) c := by
    induction es with
    | nil => simp [Window.read]
    | cons a es ih =>
      rw [List.forall_mem_cons,ih]
      cases a with
      | inl v => exact and_iff_right (fun _ => rfl)
      | inr e =>
        change _ ↔ ∀ f ∈ e::Window.read es, (P.time f).val = T.first i → B.allow i (B.observe f) c
        rw [List.forall_mem_cons]
        rfl
  have ho : (∀ e ∈ es, Here T i (G.time e).val → G.offer e c) ↔
      ∀ e ∈ Window.read es, Here T i (P.time e).val → P.offer e c := by
    clear hw
    induction es with
    | nil => simp [Window.read]
    | cons a es ih =>
      rw [List.forall_mem_cons,ih]
      cases a with
      | inl v => exact and_iff_right (fun _ => rfl)
      | inr e =>
        change _ ↔ ∀ f ∈ e::Window.read es, Here T i (P.time f).val → P.offer f c
        rw [List.forall_mem_cons]
        rfl
  unfold permits
  rw [hw,ho]
  simp [Window.graph,and_assoc]

open Chains
variable {r : ℕ} (keep : E → Bool) (R : Fin r → Row σ E)

def ticket (r : ℕ) : Arrival ι (Ticket E r) ν k :=
  { B with observe := fun e => B.observe e.1 }

theorem on_tickets [DecidableEq σ] [DecidableEq E] (i : ι) (c : Fin k)
    (es : List (Ticket E r)) :
    (B.ticket r).permits T (graph P keep R) i c es ↔
      B.permits T P i c (original es) := by
  simp only [permits,original,List.forall_mem_map]
  rfl

end Arrival

end SAP.Cells
