/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeBundleInfo

@[expose] public section

/-! Recovering marked intervals, direct reservations and packed cells from the chosen path. -/
namespace SAP.Runtime
open Cells


open Bundles
variable {S F : Type}

variable {Ω Γ : Type 1} {R T A : Type} [Code R] [Code T] [Code S] [Code F] [Code A]
    {e : Ω → R} {P : Ω → BundleSheet S F}
    {i : ∀ x, (P x).D.Label} {a : ∀ x, (P x).Arc}
    {v : ∀ x, (P x).Exp} {q : ∀ x, Option (P x).α} {c : ∀ x, Fin (P x).k}
    {s : ∀ x, (P x).Node} {b : ∀ x, (P x).Edge}

structure HasBundleResult (e : Ω → R) (P : Ω → BundleSheet S F)
    (b : ∀ x, Bundles.Result (P x).D.Label (P x).α (P x).J (P x).k) : Prop where
  marks : Scan e (fun x => (b x).route) (fun x => (P x).name)
  bundle : HasTab e (fun x => (P x).D) (fun x i => (P x).pick ((b x).bundle i))
  selection : HasAnswer e (fun x => (P x).D)
    (fun x => ⟨assigned (b x).cell,(b x).addr⟩)

omit [Code S] [Code F] in
theorem BundleSheet.retrieve (P : BundleSheet S F) (i : P.D.Label) (es : List P.Edge) :
    (((es.map fun a => (P.D.job a.task,P.pick a.bundle)).lookup (P.D.job i)).getD []) =
      P.pick (Bundles.retrieve i es) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rw [Bundles.retrieve]
    by_cases h : i = a.task
    · simp [h]
    · have h' : P.D.job i ≠ P.D.job a.task := fun he => h (P.D.job_inj he)
      rw [ite_eq_right h,List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr h']
      exact ih

theorem HasBundles.retrieve (h : HasBundles e P) {es : ∀ x, List (P x).Edge}
    (hs : HasRoute e (fun x => (P x).graph) es) :
    HasTab e (fun x => (P x).D) (fun x i => (P x).pick (Bundles.retrieve i (es x))) := by
  let r := read es e (fun x => (P x).arc)
  have he : HasBundleArc r (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have pairs := Scan.map hs (fun x a => ((P x).D.job a.task,(P x).pick a.bundle))
    (he.job.pair he.pick)
  apply h.marks.board.data.tab
  apply ((pairs.capture.lookup HasJobs.item).getD (.const [])).congr
  intro u
  exact (P u.w).retrieve u.item (es u.w)

set_option synthInstance.maxSize 512 in
theorem HasBundles.joint [DecidableEq S] [DecidableEq F] (h : HasBundles e P)
    (bounds : ∀ x, (P x).B.Bounds) (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    HasBundleResult e P (fun x => (P x).M.joint (P x).B (P x).bundles (bounds x) η hp hu) := by
  let z := fun x => (P x).graph.N.solve (P x).B (bounds x) η hp hu
  have hh : HasSolution e (fun x => (P x).graph) z :=
    h.net.solve (m := fun x => (P x).m) (B := fun x => (P x).B) h.marks.board bounds η hp hu
  have hr : HasRoute e (fun x => (P x).graph) (fun x => (z x).route) := hh.fst
  have raw : HasRoute e (fun x => (P x).net) (fun x => (z x).route.map Bundles.Arc.raw) := by
    apply Scan.mapTo hr
    exact (Runs.input _).snd.snd.fst
  exact ⟨MarkSheet.selected (P := fun x => (P x).toMarkSheet) raw,
    h.retrieve (es := fun x => (z x).route) hr,hh.snd.snd⟩

end SAP.Runtime
