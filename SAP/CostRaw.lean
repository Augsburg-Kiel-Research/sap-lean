/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPermit
public import SAP.RuntimeArena

@[expose] public section

/-! The network solver returns a path, assignment table and physical addresses. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

namespace Net
variable (B : Net S F)
abbrev Path := Network.Walk B.D.Label B.E B.k
abbrev Output := Network.Solution B.D.Label B.E B.k
abbrev Assign := B.D.Label → Option (Fin B.k)

def selection (z : B.Output) : Answer B.D.Label := ⟨assigned z.cell,z.addr⟩
def cells (f : B.Assign) := B.D.tab fun i => (f i).map Fin.val
def output (z : B.Output) := (B.route z.route, B.cells z.cell, B.D.answer (B.selection z))

end Net
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Net S F}

abbrev HasSolution (e : Ω → R) (P : Ω → Net S F) (z : ∀ x, (P x).Output) :=
  Runs e (fun x => (P x).output (z x))

abbrev HasTrace (e : Ω → R) (P : Ω → Net S F) (w : ∀ x, (P x).Path) :=
  Runs e (fun x => (((w x).1.map fun p => ((P x).edge p.1,p.2)),
    (P x).D.picks (P x).k (w x).2))

variable {z : ∀ x, (P x).Output} {w : ∀ x, (P x).Path}

omit [Code S] in
theorem HasTrace.raw (h : HasTrace e P w) :
    HasRoute e P (fun x => Network.raw (w x)) := by
  apply (h.fst.reverse.select (fun _ => Prod.fst) Runs.slot.fst).congr
  intro x
  simp only [Network.raw,List.map_reverse,List.map_map,Function.comp_def]

theorem HasSolution.reward (h : HasSolution e P z) (hN : HasNet e P) :
    Runs e (fun x => (P x).N.score (P x).D.X (z x)) := by
  have hr : HasRoute e P (fun x => (z x).route) := h.fst
  have ha : HasAnswer e (fun x => (P x).D) (fun x => (P x).selection (z x)) := h.snd.snd
  exact (hN.reward hr).add (ha.value hN.data)

variable [DecidableEq S] {m : Ω → ℕ}
    (B : ∀ x, Board (P x).D.X (m x) (P x).k)

theorem HasNet.fallback (h : HasNet e P)
    (hl : HasJobs e (fun x => (P x).D) (fun x => (B x).T.ids)) :
    HasSolution e P (fun x => (P x).N.fallback (B x)) := by
  have hr := h.best hl.rev h.start
  have hc := h.data.tab (fun _ _ => (none : Option ℕ)) (Runs.const none)
  apply (hr.pair (hc.pair h.data.skip)).congr
  intro x
  have he : assigned (fun _ : (P x).D.Label => (none : Option (Fin (P x).k))) = ∅ := by
    ext; simp [assigned]
  simp only [Net.output,Net.selection,Net.cells,Network.fallback,he,Instance.skip]
  rfl

end SAP.Runtime
