/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostNext
public import SAP.CostSolve

@[expose] public section

/-! Dead ends are made total by inserting a single dummy edge. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Chart S F}

variable {l : ∀ x, List (P x).D.Label} {i : ∀ x, (P x).D.Label}
    {s : ∀ x, (P x).σ} {v : ∀ x, List (P x).σ}

variable {m : Ω → ℕ} (T : ∀ x, Schedule (P x).D.X (m x))

theorem HasChart.label (h : HasChart e P) (hk : Runs e (fun x => (P x).k))
    {a : ∀ x, Option (P x).E} (ha : HasMaybe e (fun x => (P x).edge) a) :
    HasSite e P (fun x => ((P x).G.network (T x)).dst (a x)) ∧
    Runs e (fun x => ((P x).G.network (T x)).reward (a x)) ∧
    HasColumns e (fun x => ((P x).G.network (T x)).limit (a x)) ∧
    HasColumns e (fun x => ((P x).G.network (T x)).allowed (a x)) := by
  let d := read (fun x => (a x).toList) e (fun x => (P x).edge)
  have hc : HasArcKey d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  obtain ⟨hd,hv,hl,ho⟩ := h.info Cursor.w (r := d) (Runs.input _).fst (a := fun u => u.item) hc
  refine ⟨?_,ha.elim (Runs.const 0) (fun x => (P x).G.reward) hv,?_,?_⟩
  · apply (ha.elim h.start (fun x a => (P x).key ((P x).G.dst a)) hd).congr
    intro x
    simp only [Diagram.network]
    cases a x <;> rfl
  · have hb := hk.columns (fun _ _ => (0 : ℕ)) (Runs.const 0)
    apply (ha.elim hb (fun x a => List.ofFn ((P x).G.limit a)) hl).congr
    intro x
    simp only [Diagram.network]
    cases a x <;> rfl
  · have hb := hk.columns (fun _ _ => false) (Runs.const false)
    apply (ha.elim hb (fun x a => List.ofFn ((P x).G.allowed a)) ho).congr
    intro x
    simp only [Diagram.network]
    cases a x <;> rfl

theorem HasChart.net [DecidableEq S] (h : HasChart e P) (hk : Runs e (fun x => (P x).k))
    (hl : HasJobs e (fun x => (P x).D) (fun x => (T x).ids)) :
    HasNet e (fun x => (P x).net (T x)) where
  data := h.data
  start := h.start
  vertices := h.vertices
  edges p _ q _ _ hi hs :=
    (h.base p q).arcs (fun u => T (p u)) (hl.base (p := p) q) hi hs
  info p _ q a ha :=
    (h.base p q).label (fun u => T (p u)) (hk.base (p := p) q) (a := a) ha

end SAP.Runtime
