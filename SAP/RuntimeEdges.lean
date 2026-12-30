/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeBoard

@[expose] public section

/-! # Testing, generating and pricing all joint sweep edges -/
namespace SAP.Runtime
open Cells


variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {P : Ω → Sheet}
    {i : ∀ x, (P x).D.Label} {v u : ∀ x, (P x).B.Vertex}
    {a : ∀ x, (P x).B.Arc} {n : Ω → ℕ}

theorem HasVertex.val (h : HasVertex e P v) :
    HasTab e (fun x => (P x).D) (fun x => (v x).val) := h

theorem HasArc.task (h : HasArc e P a) :
    HasJob e (fun x => (P x).D) (fun x => (a x).task) := h.fst

theorem HasArc.src (h : HasArc e P a) :
    HasVertex e P (fun x => (a x).src) := h.snd.fst

theorem HasArc.dst (h : HasArc e P a) :
    HasVertex e P (fun x => (a x).dst) := h.snd.snd.fst

theorem HasArc.code (h : HasArc e P a) :
    Runs e (fun x => (a x).code) := h.snd.snd.snd

theorem HasSheet.past (h : HasSheet e P) (k : HasJob e (fun x => (P x).D) i) :
    HasJobs e (fun x => (P x).D) (fun x => (P x).B.past (i x)) :=
  Scan.reverse (Scan.before h.ids.rev (i := i) (fun x => (P x).D.job_inj) k)

theorem HasSheet.future (h : HasSheet e P) (k : HasJob e (fun x => (P x).D) i) :
    HasJobs e (fun x => (P x).D) (fun x => (P x).B.future (i x)) :=
  Scan.after h.ids.rev (i := i) (fun x => (P x).D.job_inj) k

theorem HasSheet.test (h : HasSheet e P) (k : HasJob e (fun x => (P x).D) i)
    (hx : HasVertex e P v) (hy : HasVertex e P u) (hn : Runs e n) :
    Runs e (fun x => (P x).B.test (i x) (v x) (u x) (n x)) := by
  have past := (h.past k).cons k
  have future := h.future k
  have z := hx.val.put h.gate.data k hn
  have last : Runs e (fun x => decide ((P x).B.future (i x) = [])) :=
    ((Scan.count future).equal (.const 0)).congr fun _ => by simp
  have y := hy.val.score past
  have labels := (hy.val.key past future).equal (z.key past future)
  have prize := h.base.value h.gate.data
  exact ((h.gate.check z past).and (h.gate.check hy.val past)).and
    (labels.conj (((z.score past).le y).conj (last.imp (prize.le y))))

theorem HasSheet.fee (h : HasSheet e P) (k : HasArc e P a) :
    Runs e (fun x => (P x).B.fee (a x)) := by
  have past := h.past k.task
  have dst := k.dst.val.score (past.cons k.task)
  exact (Runs.const 0).max ((dst.sub (k.src.val.score past)).sub (k.task.pay k.code))

theorem HasSheet.edges (h : HasSheet e P) (k : HasJob e (fun x => (P x).D) i)
    (hx : HasVertex e P v) :
    Scan e (fun x => (P x).B.edges (i x) (v x)) (fun x => (P x).arc) := by
  let c := read (fun x => (P x).B.graph.vertices) e (fun x => (P x).vertex)
  let d := read (fun u => List.range ((P u.w).B.grid.length+1)) c (fun _ n => n)
  have hy : HasVertex c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hs : HasSheet d (fun u => P u.w.w) := h.capture.capture
  have hi : HasJob d (fun u => (P u.w.w).D) (fun u => i u.w.w) := k.capture.capture
  have hv : HasVertex d (fun u => P u.w.w) (fun u => v u.w.w) := hx.capture.capture
  have hu : HasVertex d (fun u => P u.w.w) (fun u => u.w.item) := hy.capture
  have hn : Runs d (fun u => u.item) := Runs.slot
  have hr : Runs c (fun u => List.range ((P u.w).B.grid.length+1)) :=
    (h.gate.menu.count.capture.plus (.const 1)).range
  have ht := hr.keep (fun u => (P u.w).B.test (i u.w) (v u.w) u.item) (hs.test hi hv hu hn)
  apply Scan.bind h.vertices
  apply Scan.mapTo ht.records
  exact k.capture.capture.pair (hx.capture.capture.pair (hy.capture.pair Runs.slot))

end SAP.Runtime
