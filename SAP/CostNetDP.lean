/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostNetStep

@[expose] public section

/-! The longest path computation scans the specified task list backwards.
Only the preceding row is retained. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Net S F}
variable [DecidableEq S] {l : ∀ x, List (P x).D.Label} {i : ∀ x, (P x).D.Label}
    {s : ∀ x, (P x).σ} {p : ∀ x, List (P x).E}
    {r : ∀ x, Network.Row (P x).σ (P x).E}

theorem HasNet.prepend (h : HasNet e P) (k : HasNetRow e P (fun x => (P x).N.table (l x)))
    (hi : HasJob e (fun x => (P x).D) i) :
    HasNetRow e P (fun x => (P x).N.table (i x :: l x)) := by
  let d := read (fun x => (P x).N.vertices) e (fun x => (P x).key)
  have he : HasNet d (fun u => P u.w) := h.capture
  have hs : HasNetVertex d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hr : HasNetRow d (fun u => P u.w) (fun u => (P u.w).N.table (l u.w)) := k.capture
  have hj : HasJob d (fun u => (P u.w).D) (fun u => i u.w) := hi.capture
  have hp := he.one (l := fun u : Cursor (fun x => (P x).N.vertices) => l u.w) hr hj hs
  have ht := h.vertices.map (fun x s =>
    ((P x).key s,(P x).route ((P x).N.best (i x :: l x) s))) (hs.pair hp)
  apply ht.congr
  intro x
  simp only [Net.row,Network.best,Network.table,List.map_map,Function.comp_def,
    Network.read_row ((P x).N.covered _)]

theorem HasNet.table (h : HasNet e P) (k : HasJobs e (fun x => (P x).D) l) :
    HasNetRow e P (fun x => (P x).N.table (l x)) := by
  let L := fun x => (l x).reverse
  let state := fun x (u : List (P x).D.Label) => (P x).row ((P x).N.table u.reverse)
  let d := stepInput L e (fun x => (P x).D.job) state
  have hh : Runs d (fun u => state u.w (u.seen ++ [u.item])) := by
    have hu : HasNet d (fun u => P u.w) := h.base Tick.w (Runs.input _).fst.fst
    have hr : HasNetRow d (fun u => P u.w)
        (fun u => (P u.w).N.table u.seen.reverse) := Runs.before
    have hi : HasJob d (fun u => (P u.w).D) (fun u => u.item) := Runs.current
    exact (hu.prepend (l := fun u => u.seen.reverse) hr hi).congr fun _ => by simp [state]
  apply (Scan.fold (Scan.reverse k) state (.const []) hh (h.size k) ?_).congr
  · intro x; simp [state]
  intro x u hu
  apply Net.row_bits
  obtain ⟨w,hw⟩ := hu
  exact ⟨w.reverse,by rw [← List.reverse_append,hw,List.reverse_reverse]⟩

theorem HasNet.best (h : HasNet e P) (k : HasJobs e (fun x => (P x).D) l)
    (hs : HasNetVertex e P s) :
    HasRoute e P (fun x => (P x).N.best (l x) (s x)) :=
  (h.table k).lookup hs

theorem HasNet.value (h : HasNet e P) (k : HasJobs e (fun x => (P x).D) l)
    (hs : HasNetVertex e P s) :
    Runs e (fun x => (P x).N.value (l x) (s x)) :=
  h.reward (h.best k hs)

end SAP.Runtime
