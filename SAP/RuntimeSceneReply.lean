/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneRetrieve

@[expose] public section

/-! # Clipping endpoint replies and decoding surveys -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


variable {q t : Ω → Option ℕ} {a b : Ω → Reply} {l u : Ω → ℕ}
    {P B : ∀ x, Scene.Fence (D x).Label} {v : Ω → ℚ} {g : Ω → ℤ}
    {i j : ∀ x, (D x).Label} {f : ∀ x, Scene.FloorTag (D x).Label}

abbrev HasTag (e : Ω → R) (q : Ω → Option ℕ) := Runs e (fun x => tagKey (q x))
abbrev HasReply (e : Ω → R) (a : Ω → Reply) := Runs e (fun x => replyKey (a x))

theorem HasTag.filter (h : HasTag e q) (p : Ω → ℕ → Bool)
    (hp : Runs (read (fun x => tagKey (q x)) e (fun _ i => i)) (fun v => p v.w v.item)) :
    HasTag e (fun x => (q x).filter (p x)) := by
  apply (h.keep p hp).congr
  intro x
  dsimp only
  cases q x with
  | none => rfl
  | some i => cases hh : p x i <;> simp [tagKey,singletonKey,Option.filter,hh]

theorem HasTag.start (h : HasTag e q) (hl : Runs e l) :
    HasTag e (fun x => (q x).filter (· == l x)) :=
  h.filter _ ((Runs.slot.equal hl.capture).congr fun _ => by apply Bool.eq_iff_iff.mpr; simp)

theorem HasTag.before (h : HasTag e q) (hu : Runs e u) :
    HasTag e (fun x => (q x).filter (fun i => decide (i ≤ u x))) :=
  h.filter _ (Runs.slot.leN hu.capture)

theorem HasTag.after (h : HasTag e q) (hl : Runs e l) :
    HasTag e (fun x => (q x).filter (fun i => decide (l x ≤ i))) :=
  h.filter _ (hl.capture.leN Runs.slot)

theorem HasReply.left (h : HasReply e a) : HasTag e (fun x => (a x).left) := h.fst
theorem HasReply.right (h : HasReply e a) : HasTag e (fun x => (a x).right) := h.snd

theorem HasReply.initial (h : HasReply e a) (hl : Runs e l) (hu : Runs e u) :
    HasReply e (fun x => Signal.initial (l x) (u x) (a x)) :=
  (h.right.start hl).pair (h.right.before hu)

theorem HasReply.final (h : HasReply e a) (hl : Runs e l) (hu : Runs e u) :
    HasReply e (fun x => Signal.final (l x) (u x) (a x)) :=
  (h.left.after hl).pair (h.left.start hu)

theorem HasReply.restrict (h : HasReply e a) (hl : Runs e l) (hu : Runs e u) :
    HasReply e (fun x => Signal.restrict (l x) (u x) (a x)) :=
  (h.left.after hl).pair (h.right.before hu)

theorem HasReply.yes (h : HasReply e a) (hl : Runs e l) (hu : Runs e u) :
    Runs e (fun x => decide ((a x).yes (l x) (u x))) := by
  have t := h.left.records.any (fun x j => decide (l x ≤ j)) (hl.capture.leN Runs.slot)
  have w := h.right.records.any (fun x j => decide (j ≤ u x)) (Runs.slot.leN hu.capture)
  apply (t.or w).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [tagKey,singletonKey,Reply.yes]

abbrev ResponseCode := Job × ReplyCode × ReplyCode
abbrev SurveyCode := List Job × List ResponseCode
abbrev BlockCode := ℕ × ℕ × SurveyCode
abbrev ReadingCode := List Source.TallCode × List Source.FloorCode

def Source.response (D : Source) : (D.Label × Reply × Reply) ↪ ResponseCode where
  toFun t := (D.key t.1,replyKey t.2.1,replyKey t.2.2)
  inj' := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; simp_all

def Source.survey (D : Source) : Survey D.Label ↪ SurveyCode where
  toFun t := (pack D.key t.tall,pack D.response t.floor)
  inj' := by rintro ⟨_,_⟩ ⟨_,_⟩ h; simp_all

def Source.block (D : Source) : Block D.Label ↪ BlockCode where
  toFun t := (t.l,t.u,D.survey t.survey)
  inj' := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; simp_all

def Source.reading (D : Source) : Reading D.Label ↪ ReadingCode where
  toFun t := (pack D.mark t.tall,pack D.body t.floor)
  inj' := by rintro ⟨_,_⟩ ⟨_,_⟩ h; simp_all

end SAP.Runtime
