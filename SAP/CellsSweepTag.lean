/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepSpan
public import SAP.CellsSweepOptimize

@[expose] public section

/-! Explicit labels have a fixed witness and lifetime. A floor record carries the replies at both natural endpoints, checked exactly there. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells


structure TallTag (ι : Type) where
  id : ι
  label : Tall
  witness : ℕ
deriving DecidableEq

structure FloorTag (ι : Type) where
  id : ι
  label : Floor
  witness : ℕ
  birth : ℕ
  death : ℕ
  head : Reply
  tail : Reply
deriving DecidableEq

structure Ongoing (ι : Type) where
  tag : FloorTag ι
  state : Reply
deriving DecidableEq

structure Crossing (ι : Type) where
  tag : FloorTag ι
  before : Reply
  after : Reply
deriving DecidableEq

structure Fence (ι : Type) where
  previous : Option ℚ
  following : Option ℚ
  tall : Finset (TallTag ι)
  floor : Finset (Ongoing ι)
deriving DecidableEq

structure Frame (ι : Type) where
  t : ℕ
  previous : Option ℚ
  reading : Option ℚ
  following : Option ℚ
  slack : ℚ
  tall : Finset (TallTag ι)
  floor : Finset (Crossing ι)
deriving DecidableEq

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

open Signal

def tallTag (L : Scene ι) (i : ι) (w : ℕ) : TallTag ι := ⟨i,L.tall i,w⟩
def floorTag (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) (w : ℕ) : FloorTag ι :=
  let p := L.Qualifier T R j
  ⟨j,L.floor j,w,L.firstSlot T R j,L.afterSlot T R j,
    near p m (T.first j),near p m (T.last j)⟩

def crossing (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) (w t : ℕ) : Crossing ι :=
  let p := L.Qualifier T R j
  ⟨L.floorTag T R j w,scan p m t,scan p m (t+1)⟩

def Crossing.src (f : Crossing ι) : Ongoing ι := ⟨f.tag,f.before⟩
def Crossing.dst (f : Crossing ι) : Ongoing ι := ⟨f.tag,f.after⟩

def Crossing.reply (f : Crossing ι) : Reply := ⟨f.after.left,f.before.right⟩

def Crossing.Steps (T : Schedule X m) (p : ℕ → Prop) [DecidablePred p] (t : ℕ)
    (f : Crossing ι) :=
  f.tag.birth ≤ t ∧ t < f.tag.death ∧
  Joins p t f.before f.after ∧
  (t = T.first f.tag.id → f.reply = f.tag.head) ∧
  (t = T.last f.tag.id → f.reply = f.tag.tail) ∧
  (¬Here T f.tag.id t → ¬p t)

theorem crossing_steps (w : ℕ) (h : L.extended T R j t) (ht : t < m) :
    (L.crossing T R j w t).Steps T (L.Qualifier T R j) t := by
  refine ⟨h.1,h.2,(correct _ m t).joins (correct _ m (t+1)) ht,?_,?_,h.outside⟩
  · intro e; change t = T.first j at e; rw [e]; rfl
  · intro e; change t = T.last j at e; rw [e]; rfl

variable [DecidableEq ι]

def Frame.src (T : Schedule X m) (e : Frame ι) : Fence ι :=
  ⟨e.previous,e.reading,e.tall.filter (fun a => T.first a.id < e.t),
    (e.floor.filter (fun f => f.tag.birth < e.t)).image Crossing.src⟩

def Frame.dst (T : Schedule X m) (e : Frame ι) : Fence ι :=
  ⟨e.reading,e.following,e.tall.filter (fun a => e.t < T.last a.id),
    (e.floor.filter (fun f => e.t+1 < f.tag.death)).image Crossing.dst⟩

def Fence.visible (X : Instance ι) (x : ℚ) (q : Fence ι) :=
  { q with floor := q.floor.filter fun f => x ≤ X.height f.tag.id }

def Frame.visible (X : Instance ι) (x : ℚ) (e : Frame ι) :=
  { e with floor := e.floor.filter fun f => x ≤ X.height f.tag.id }

end Scene
end SAP.Quantitative.Saturation
