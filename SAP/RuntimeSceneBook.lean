/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneTiles
public import SAP.CostChains

@[expose] public section

/-! # The local path instance and access to a tile by its catalogue index -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


variable {E : ∀ x, List (Scene.Step (D x).Label (m x))}
    {b : ∀ x, Scene.Step (D x).Label (m x)}
    {t : ∀ x, Scene.Record (D x).Label}
    {rs : ∀ x, List (Scene.Record (D x).Label)}
    {r : ∀ x, Scene.Region (D x).Label}
    {f : ∀ x, Scene.Frame (D x).Label}
    {F : ∀ x, Scene.Parcel (D x).Label}
    {g : Ω → ℤ} {v w : Ω → ℚ} {flag : Ω → Bool}


theorem Scan.readAt {I : Ω → Type} {a : ∀ x, I x → A} {l : ∀ x, List (I x)}
    [Inhabited A] (h : Scan e l a) {i : ∀ x, Fin (l x).length}
    (hi : Runs e (fun x => (i x).val)) :
    Runs e (fun x => a x ((l x).get (i x))) := by
  apply ((h.atIndex hi).getD (.const default)).congr
  intro x
  simp

theorem HasSweepStep.src (h : HasSweepStep e D m b) :
    HasPort e D (fun x => (b x).src) := h.fst

theorem HasSweepStep.dst (h : HasSweepStep e D m b) :
    HasPort e D (fun x => (b x).dst) := h.snd.fst

theorem HasSweepStep.dates (h : HasSweepStep e D m b) :
    Scan e (fun x => (b x).dates) (fun _ i => i.val) := h.snd.snd.fst

theorem HasSweepStep.info (h : HasSweepStep e D m b) {i : ∀ x, Fin (m x)}
    (hi : Runs e (fun x => (i x).val)) :
    HasReading e D (fun x => (b x).info (i x)) :=
  HasColumns.apply (f := fun x j => (D x).reading ((b x).info j))
    h.snd.snd.snd.fst (i := i) hi

theorem HasSweepStep.higher (h : HasSweepStep e D m b) :
    HasHigher e D (fun x => (b x).higher) := h.snd.snd.snd.snd.fst

theorem HasSweepStep.credit (h : HasSweepStep e D m b) :
    Runs e (fun x => (b x).credit) := h.snd.snd.snd.snd.snd.fst

theorem HasSweepStep.saved (h : HasSweepStep e D m b) :
    HasParcel e D m (fun x => (b x).saved) := h.snd.snd.snd.snd.snd.snd

theorem HasSweepSteps.item :
    HasSweepStep (read E e (fun x => (D x).tile (m x))) (fun u => D u.w)
      (fun u => m u.w) (fun u => u.item) := Runs.item _ _ _

structure SweepTask where
  D : Source
  m : ℕ
  J : Scene.Job D.X m
  g : ℤ
  start : Scene.Vertex D.Label
  goal : Scene.Vertex D.Label
  tiles : List (Scene.Step D.Label m)

namespace SweepTask
variable (P : SweepTask)

abbrev C := Scene.catalog P.J P.g P.start P.goal P.tiles

def state : P.C.State ↪ Source.VertexCode where
  toFun s := P.D.vertex s.val
  inj' := by intro a b he; exact Subtype.ext (P.D.vertex.injective he)

def arc : P.C.Arc ↪ ℕ × ℕ where
  toFun a := (a.1.val,a.2.val)
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

def clock : ClockGraph Source.VertexCode (ℕ × ℕ) (ℕ × ℕ) where
  D := P.D
  m := P.m
  k := P.C.count
  σ := P.C.State
  E := P.C.Arc
  ν := P.C.Arc
  key := P.state
  edge := P.arc
  obs := P.arc
  G := P.C.program P.J.T
  A := P.C.arrival P.J.T

end SweepTask

variable {P : Ω → SweepTask}
    {a : ∀ x, (P x).C.Arc} {i : ∀ x, (P x).C.Index} {j : ∀ x, (P x).D.Label}
    {s : ∀ x, (P x).C.State}

structure HasTask (e : Ω → R) (P : Ω → SweepTask) : Prop where
  scene : HasScene e (fun x => (P x).D) (fun x => (P x).J)
  ids : HasJobs e (fun x => (P x).D) (fun x => (P x).J.T.ids)
  rank : Runs e (fun x => (P x).g)
  start : HasPort e (fun x => (P x).D) (fun x => (P x).start)
  goal : HasPort e (fun x => (P x).D) (fun x => (P x).goal)
  tiles : HasSweepSteps e (fun x => (P x).D) (fun x => (P x).m) (fun x => (P x).tiles)

theorem HasTask.base (h : HasTask e P) (p : Γ → Ω) {r : Γ → A}
    (k : Runs r (fun x => e (p x))) : HasTask r (fun x => P (p x)) :=
  ⟨h.scene.base p k,h.ids.base (p := p) k,h.rank.base (p := p) k,
    h.start.base (p := p) k,h.goal.base (p := p) k,h.tiles.base (p := p) k⟩

theorem HasTask.capture (h : HasTask e P)
    {I : Ω → Type} {l : ∀ x, List (I x)} {a : ∀ x, I x → A} :
    HasTask (read l e a) (fun u => P u.w) :=
  h.base Cursor.w (Runs.input _).fst

theorem HasTask.get (h : HasTask e P) (hi : Runs e (fun x => (i x).val)) :
    HasSweepStep e (fun x => (P x).D) (fun x => (P x).m)
      (fun x => (P x).tiles.get (i x)) :=
  Scan.readAt h.tiles (i := i) hi

theorem HasTask.cells (h : HasTask e P) :
    HasScenePalette e (fun x => (P x).J.R) (fun x => (P x).J.a) (fun x => (P x).g) :=
  h.scene.radius.scenePalette h.scene.shift h.rank

theorem HasTask.board (h : HasTask e P) (K : ℕ) (hk : ∀ x, (P x).C.count = K) :
    HasBoard e (fun x => (P x).D) (fun x => Palette.board (P x).J.T
      (P x).J.R (P x).J.a (P x).g) := by
  have ht : HasSchedule e (fun x => (P x).D) (fun x => (P x).J.T) :=
    ⟨h.scene.data,h.scene.times,h.ids,h.scene.first,h.scene.last⟩
  exact ht.sceneBoard h.cells K hk

end SAP.Runtime
