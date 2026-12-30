/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneBook

@[expose] public section

/-! # A credited chain graph with a two-coordinate arrival alphabet -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


variable {P : Ω → SweepTask}
    {a : ∀ x, (P x).C.Arc} {i : ∀ x, (P x).C.Index} {j : ∀ x, (P x).D.Label}
    {s : ∀ x, (P x).C.State}

namespace HasTask

theorem times (h : HasTask e P) :
    Scan e (fun x => (P x).C.ts) (fun _ i => i.val) := by
  apply h.scene.times.finRange.filter
  exact (h.start.snd.fst.capture.leN (Runs.item _ _ _)).conj
    ((Runs.item _ _ _).leN (h.goal.snd.fst.subN (.const 1)).capture)

theorem vertices (h : HasTask e P) :
    Scan e (fun x => (P x).C.vertices) (fun x => (P x).D.vertex) := by
  apply Scan.cons _ h.start
  apply Scan.cons _ h.goal
  apply Scan.append
  · apply Scan.mapTo h.tiles
    exact (Runs.item _ _ _).fst
  apply Scan.mapTo h.tiles
  exact (Runs.item _ _ _).snd.fst

theorem survey (h : HasTask e P) :
    HasSurvey e (fun x => (P x).D) (fun x => (P x).C.survey (P x).J.T) :=
  h.scene.decode (P := fun x => (P x).start.1) (B := fun x => (P x).goal.1)
    h.start.fst h.goal.fst h.start.snd.fst (h.goal.snd.fst.subN (.const 1)) h.rank

theorem allow (h : HasTask e P) (hj : HasJob e (fun x => (P x).D) j) :
    HasColumns e (fun x => ((P x).C.program (P x).J.T).allow (j x)) := by
  apply h.cells.count.columns
  exact (h.scene.query.test.conj (h.scene.ask h.survey h.start.snd.fst
    (h.goal.snd.fst.subN (.const 1)) hj)).compl.capture

theorem permits (h : HasTask e P) (hj : HasJob e (fun x => (P x).D) j)
    (ha : Runs e (fun x => (P x).arc (a x))) :
    HasColumns e (fun x => ((P x).C.arrival (P x).J.T).allow (j x) (a x)) := by
  have ht := h.get (i := fun x => (a x).1) ha.fst
  have hr := ht.info (i := fun x => (a x).2) ha.snd
  apply h.cells.count.columns
  exact (h.scene.allow hr ht.higher hj).capture

theorem offer (h : HasTask e P) (ha : Runs e (fun x => (P x).arc (a x))) :
    HasColumns e (fun x => ((P x).C.program (P x).J.T).offer (a x)) := by
  let c := read (fun x => List.finRange (P x).C.count) e (fun _ i => i.val)
  have hc : HasTask c (fun u => P u.w) := h.capture
  have ht := h.get (i := fun x => (a x).1) ha.fst
  have hr := ht.info (i := fun x => (a x).2) ha.snd
  have hu : Runs c (fun u => u.item.val) := Runs.item _ _ _
  have hw := hc.cells.get (c := fun u : Cursor (fun x => List.finRange (P x).C.count) => u.item) hu
  apply h.cells.count.columns
  exact hc.scene.free hr.capture hw

theorem clock (h : HasTask e P) : HasClockGraph e (fun x => (P x).clock) where
  start := h.start
  vertices := h.vertices.attach
  accept q _ hk s hs := by
    have hc := h.base q hk
    exact Runs.embEq (fun x => (P (q x)).D.vertex) (v := fun x => (s x).val)
      (w := fun x => (P (q x)).goal) hs hc.goal
  edges _ _ _ _ _ _ _ := .const []
  info q _ hk a ha := by
    have hc := h.base q hk
    exact ⟨(hc.get (i := fun x => (a x).1) ha.fst).dst,.const 0,ha.snd,
      hc.offer (a := a) ha,ha⟩
  allow q _ hk j hj := (h.base q hk).allow hj
  states := (Scan.count h.tiles).finRange.product h.scene.times.finRange
  permits q _ hk j a hj ha := (h.base q hk).permits (a := a) hj ha

theorem row (h : HasTask e P) (hi : Runs e (fun x => (i x).val)) :
    Runs e (fun x => (P x).clock.line ((P x).C.row (i x))) := by
  have ht := h.get (i := i) hi
  refine ht.src.pair (Runs.pair ?_ ht.credit)
  apply ht.dates.mapTo
  exact hi.capture.pair (Runs.item _ _ _)

theorem chains (h : HasTask e P) :
    HasChains e (fun x => (P x).clock) (fun x => (P x).C.keep) (fun x => (P x).C.row) where
  clock := h.clock
  lines := by
    apply (Scan.count h.tiles).columns
    let c := read (fun x => List.finRange (P x).tiles.length) e (fun _ i => i.val)
    have hc : HasTask c (fun u => P u.w) := h.capture
    exact hc.row (i := fun u : Cursor (fun x => List.finRange (P x).tiles.length) => u.item)
      (Runs.item _ _ _)
  keepEdge _ _ _ _ _ := .const false

end HasTask
end SAP.Runtime
