/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedLabels
public import SAP.CellsTimeMixedLoop

@[expose] public section

/-! Filtering for complete paths and returning the most profitable reconstructed packing. -/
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

theorem HasMixRoute.tasks (h : HasMixRoute e P es)
    (hi : HasJob e (fun x => (P x).D) i) :
    Runs e (fun x => decide (i x ∈ ((P x).C.explicit (es x)).tasks)) := by
  let c := read es e (fun x => (P x).edge)
  have he : HasMixArc c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  apply (Scan.any h (fun x b => decide ((P x).C.present b.2 (i x)))
    (he.frame.present hi.capture)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [Controls.explicit]

theorem HasMixRoute.explicit (h : HasMixRoute e P es) (hp : HasMixed e P) :
    HasAnswer e (fun x => (P x).D) (fun x => (P x).C.explicit (es x)) := by
  let c := read (fun x => (P x).D.ids) e (fun x => (P x).D.job)
  have hc : HasMixRoute c (fun u => P u.w) (fun u => es u.w) := h.capture
  have hi : HasJob c (fun u => (P u.w).D) (fun u => u.item) := HasJobs.item
  unfold HasAnswer Source.answer
  apply hp.schedule.data.tab
  exact (hc.tasks hi).pair (hc.addr hp.capture hi)

theorem HasMixRow.finish (h : HasMixRow e P r) (hp : HasMixed e P) :
    HasAnswer e (fun x => (P x).D) (fun x => (P x).C.finish (r x)) := by
  have he : HasMixRoute e P (fun x => (r x).steps) := h.snd.fst
  have hb : HasAnswer e (fun x => (P x).D) (fun x => (r x).body) := h.snd.snd
  exact (he.explicit hp).combine hb hp.schedule.data

theorem HasMixRow.full (h : HasMixRow e P r) (hp : HasMixed e P) :
    Runs e (fun x => decide ((r x).steps.map Prod.fst = List.finRange (P x).m)) := by
  have he : HasMixRoute e P (fun x => (r x).steps) := h.snd.fst
  have hh := Scan.map he (fun _ b => b.1.val) (Runs.item _ _ _).fst
  apply (hh.equal hp.schedule.times.range).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hu : Function.Injective (List.map (@Fin.val (P x).m)) :=
    List.map_injective_iff.mpr Fin.val_injective
  simpa [List.map_map,Function.comp_def] using
    (hu.eq_iff (a := (r x).steps.map Prod.fst) (b := List.finRange (P x).m))

theorem HasMixed.outputs (h : HasMixed e P) :
    HasAnswers e (fun x => (P x).D)
      (fun x => (P x).C.outputs (P x).T (P x).small (P x).a) := by
  let l := fun x => (P x).C.records (P x).T (P x).small (P x).a
  let p := fun x (r : (P x).Row) => decide (r.steps.map Prod.fst = List.finRange (P x).m)
  let c := read l e (fun x => (P x).saved)
  have hc : HasMixRow c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  let d := read (fun x => (l x).filter (p x)) e (fun x => (P x).saved)
  have hd : HasMixRow d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  exact Scan.mapTo (Scan.filter h.records p (hc.full h.capture)) (fun x => (P x).C.finish)
    (fun x => (P x).D.answer) (hd.finish h.capture)

theorem HasMixed.solve (h : HasMixed e P) :
    HasAnswer e (fun x => (P x).D)
      (fun x => (P x).C.solve (P x).T (P x).small (P x).a) :=
  h.outputs.best h.schedule.data

end SAP.Runtime
