/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeBundleTest

@[expose] public section

/-! Appending reservation choices to raw mark transitions and enumerating the augmented vertices. -/
namespace SAP.Runtime
open Cells


open Bundles
variable {S F : Type}

variable {Ω Γ : Type 1} {R T A : Type} [Code R] [Code T] [Code S] [Code F] [Code A]
    {e : Ω → R} {P : Ω → BundleSheet S F}
    {i : ∀ x, (P x).D.Label} {a : ∀ x, (P x).Arc}
    {v : ∀ x, (P x).Exp} {q : ∀ x, Option (P x).α} {c : ∀ x, Fin (P x).k}
    {s : ∀ x, (P x).Node} {b : ∀ x, (P x).Edge}

theorem HasBundles.vertices (h : HasBundles e P) :
    Scan e (fun x => (P x).graph.N.vertices) (fun x => (P x).graph.key) := by
  obtain ⟨K,hK⟩ := h.marks.board.columns
  have hc := h.marks.board.times.clocksAt K hK
  change Scan e (fun x => (P x).net.N.vertices.product (clocks (P x).m (P x).k)) _
  unfold List.product
  apply Scan.bind h.marks.vertices
  apply Scan.mapTo hc.capture
  exact (Runs.input _).fst.snd.pair (Runs.input _).snd

theorem HasBundles.pickEdges (h : HasBundles e P)
    (hi : HasJob e (fun x => (P x).D) i)
    (ha : HasMarkArc e (fun x => (P x).toMarkSheet) a)
    (hv : HasExpiry e v) :
    Scan e (fun x =>
      ((none :: ((P x).bundles.choices (i x)).map some).filter fun q =>
        decide ((P x).bundles.test (P x).B.T (P x).M.network (v x) (i x) (a x) q)).map
         fun q => (⟨i x,a x,v x,q⟩ : (P x).Edge)) (fun x => (P x).arc) := by
  let r := read (fun x => none :: ((P x).bundles.choices (i x)).map some) e (fun x => (P x).pick)
  have hc : HasBundles r (fun u => P u.w) := h.capture
  have hq : HasPick r (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have ok := hc.test (i := fun u : Cursor (fun x => none :: ((P x).bundles.choices (i x)).map some) => i u.w) (a := fun u : Cursor (fun x => none :: ((P x).bundles.choices (i x)).map some) => a u.w)
    (v := fun u : Cursor (fun x => none :: ((P x).bundles.choices (i x)).map some) => v u.w) hi.capture ha.capture hv.capture hq
  apply Scan.mapTo (Scan.filter (h.options hi)
    (fun x q => decide ((P x).bundles.test (P x).B.T (P x).M.network (v x) (i x) (a x) q)) ok)
  exact hi.capture.pair (ha.capture.pair (hv.capture.pair (Runs.item _ _ _)))

theorem HasBundles.edges (h : HasBundles e P) (hi : HasJob e (fun x => (P x).D) i)
    (hs : HasNetVertex e (fun x => (P x).graph) s) :
    HasRoute e (fun x => (P x).graph) (fun x => (P x).graph.N.edges (i x) (s x)) := by
  let r := read (fun x => (P x).M.choices (i x) (s x).1) e (fun x => (P x).edge)
  have hc : HasBundles r (fun u => P u.w) := h.capture
  have ha : HasMarkArc r (fun u => (P u.w).toMarkSheet) (fun u => u.item) := Runs.item _ _ _
  have he := h.marks.choices (s := fun x => (s x).1) hi hs.fst
  exact Scan.bind he (fun x a =>
      ((none :: ((P x).bundles.choices (i x)).map some).filter fun q =>
        decide ((P x).bundles.test (P x).B.T (P x).M.network (s x).2 (i x) a q)).map
         fun q => (⟨i x,a,(s x).2,q⟩ : (P x).Edge)) (fun x => (P x).arc)
      (hc.pickEdges (i := fun u : Cursor (fun x => (P x).M.choices (i x) (s x).1) => i u.w)
        (v := fun u : Cursor (fun x => (P x).M.choices (i x) (s x).1) => (s u.w).2)
        hi.capture ha hs.snd.capture)

end SAP.Runtime
