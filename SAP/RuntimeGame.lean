/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeArena
public import SAP.RuntimeVector

@[expose] public section

/-! # Moving from a graph edge to a policy action -/
namespace SAP.Runtime
open Cells


open Policy Planner
set_option synthInstance.maxSize 1024

variable {Ω Γ : Type 1} {R T S F : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Arena S F} {m : Ω → ℕ}
    {C : ∀ x, Fixed.Config (P x).D.X (m x) (P x).k}

structure GameInput (e : Ω → R) (P : Ω → Arena S F) {m : Ω → ℕ}
    (C : ∀ x, Fixed.Config (P x).D.X (m x) (P x).k) : Prop where
  arena : HasArena e P
  cfg : HasConfig e (fun x => (P x).D) C

theorem GameInput.base (h : GameInput e P C) (p : Γ → Ω) {r : Γ → T}
    (k : Runs r (fun x => e (p x))) :
    GameInput r (fun x => P (p x)) (fun x => C (p x)) :=
  ⟨h.arena.base p k,h.cfg.base p k⟩

theorem GameInput.capture (h : GameInput e P C) {A : Type} [Code A]
    {I : Ω → Type} {l : ∀ x, List (I x)} {a : ∀ x, I x → A} :
    GameInput (read l e a) (fun u => P u.w) (fun u => C u.w) :=
  h.base Cursor.w (Runs.input _).fst

variable {q : ∀ x, Fin (P x).k → RecordState} {a : ∀ x, (P x).E}
    {i : ∀ x, (P x).D.Label} {c : ∀ x, Fin (P x).k}

theorem GameInput.clear (h : GameInput e P C) (hq : HasClocks e q) (ha : HasEdge e P a) :
    Runs e (fun x => (P x).G.clear (q x) (a x)) := by
  let r := read (fun x => List.finRange (P x).k) e (fun _ i => i.val)
  have hc : HasClocks r (fun u => q u.w) := hq.capture
  have v := hc.apply (i := fun u => u.item) (Runs.item _ _ _)
  have ht := (h.arena.info id (Runs.input _) (a := a) ha).2.2.1
  have lim : HasColumns r (fun u => (P u.w).G.limit (a u.w)) := ht.capture
  apply h.cfg.cols.forallFin
  exact v.stop.leN (lim.apply (i := fun u => u.item) (Runs.item _ _ _))

theorem GameInput.allowed (h : GameInput e P C) (ha : HasEdge e P a)
    (hi : HasJob e (fun x => (P x).D) i) (hc : Runs e (fun x => (c x).val)) :
    Runs e (fun x => (P x).G.allowed (a x) (c x) && (C x).allowed (i x) (c x)) := by
  have ht := (h.arena.info id (Runs.input _) (a := a) ha).2.2.2
  exact (HasColumns.apply ht (i := c) hc).and (h.cfg.allowed (c := c) hi hc)

theorem GameInput.next (h : GameInput e P C) (hq : HasClocks e q)
    (ha : HasEdge e P a) (hi : HasJob e (fun x => (P x).D) i)
    (hc : Runs e (fun x => (c x).val)) (ok : ∀ x, (C x).allowed (i x) (c x))
    (b : Bool) :
    Runs e (fun x => (P x).stateKey (C x)
      (Graph.takeNext (C x) (P x).G (q x) (a x) (i x) (c x) b)) := by
  have dest := (h.arena.info id (Runs.input _) (a := a) ha).1
  have next := h.cfg.next hq hi hc ok b
  apply (next.select (fun x j => ((P x).key ((P x).G.dst (a x)),j))
    (dest.capture.pair Runs.slot)).congr
  intro x
  unfold Graph.takeNext
  cases (C x).next (q x) (i x) (c x) b <;> rfl

end SAP.Runtime
