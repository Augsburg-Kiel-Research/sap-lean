/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedGood
public import SAP.CellsTimeMixedLinks
public import SAP.CellsTimeMixedMenu

@[expose] public section

/-! Every transition is checked before computing the newly arriving profit. -/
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

theorem HasMixed.transitions (h : HasMixed e P) (hu : Runs e (fun x => (u x).val)) :
    Scan e (fun x => (P x).C.frames.map fun f => (u x,f)) (fun x => (P x).edge) := by
  apply Scan.mapTo h.frames
  exact hu.capture.pair (Runs.item _ _ _)

theorem HasMixed.edges (h : HasMixed e P) (hu : Runs e (fun x => (u x).val))
    (hs : HasMixKey e P s) :
    Scan e (fun x => (P x).N.edges (u x) (s x)) (fun x => (P x).edge) := by
  let c := read (fun x => (P x).C.frames.map fun f => (u x,f)) e (fun x => (P x).edge)
  have hc : HasMixed c (fun y => P y.w) := h.capture
  have he : HasMixArc c (fun y => P y.w) (fun y => y.item) := Runs.item _ _ _
  have ok : Runs c (fun y => decide ((P y.w).C.left (P y.w).T y.item = s y.w)) := by
    classical
    apply ((he.left hc).equal hs.capture).congr
    intro y
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (P y.w).key.injective.eq_iff
  exact Scan.filter (h.transitions (u := u) hu)
    (fun x b => decide ((P x).C.left (P x).T b = s x ∧ (P x).C.Good (P x).T b))
    (ok.conj (he.good hc))

theorem HasMixArc.charge (h : HasMixArc e P b) (hp : HasMixed e P) :
    Runs e (fun x => (P x).N.reward (b x)) := by
  let c := read (fun x => (P x).D.ids) e (fun x => (P x).D.job)
  have hc : HasMixed c (fun y => P y.w) := hp.capture
  have he : HasMixArc c (fun y => P y.w) (fun y => b y.w) := h.capture
  have hi : HasJob c (fun y => (P y.w).D) (fun y => y.item) := HasJobs.item
  have ht : HasAnswer e (fun x => (P x).D) (fun x =>
      ⟨(P x).C.charge (P x).T (b x),fun _ => 0⟩) := by
    unfold HasAnswer Source.answer
    apply hp.schedule.data.tab
    apply Runs.pair _ (.const 0)
    apply ((he.frame.present hi).conj ((hc.schedule.first.apply hi).equal he.time)).congr
    intro y
    simp [Controls.charge]
  exact ht.value hp.schedule.data

end SAP.Runtime
