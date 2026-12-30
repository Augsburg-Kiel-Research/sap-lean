/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepProjection
public import SAP.CellsSweepHidden
public import SAP.CellsSweepSelect

@[expose] public section

/-! The local checks read just one frame. Labels, witness slots, meter values and ordered pairs of bodies are tested independently. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable {M : Menu ι} {d : TallTag ι} {e : Frame ι} {f z : Crossing ι}

def reaches (X : Instance ι) (j : ι) (v : Option ℚ) : Prop :=
  match v with
  | none => False
  | some q => (1-1/2^146)*q ≤ X.height j

instance (X : Instance ι) (j : ι) (v : Option ℚ) : Decidable (reaches X j v) := by
  cases v <;> unfold reaches <;> infer_instance

def close (X : Instance ι) (M : Menu ι) (A j : ι) :=
  (1-M.κ)*r X A ≤ X.height j

instance (X : Instance ι) (M : Menu ι) (A j : ι) : Decidable (close X M A j) :=
  inferInstanceAs (Decidable ((1-M.κ)*r X A ≤ X.height j))

variable (T M R e d f z)

@[mk_iff] structure TallTag.Valid (d : TallTag ι) : Prop where
  shape : d.label ∈ M.tall d.id
  here : Here T d.id e.t
  located : Here T d.id d.witness
  place : 0 ≤ d.label.main ∧ d.label.main ≤ r X d.id ∧ r X d.id ≤ R
  clear : d.label.v/2^154 ≤ d.label.main ∧ d.label.v/2^154 ≤ r X d.id - d.label.main
  wide : r X d.id/2^96 ≤ d.label.band ∧ d.label.band ≤ r X d.id
  value : 0 ≤ d.label.v ∧ d.label.v ≤ e.slack ∧ e.slack ≤ r X d.id
  attained : e.t = d.witness → e.slack = d.label.v
  reading : e.reading = some (min d.label.band e.slack)
  reason : e.slack = r X d.id ∨ ∃ f ∈ e.floor, Here T f.tag.id e.t ∧
    close X M d.id f.tag.id ∧ r X d.id - X.height f.tag.id = e.slack

instance [DecidableEq ι] : Decidable (d.Valid T R M e) := decidable_of_iff _ (TallTag.valid_iff ..).symm

@[mk_iff] structure Crossing.Valid (f : Crossing ι) : Prop where
  shape : f.tag.label ∈ M.floor f.tag.id
  born : f.tag.birth ≤ T.first f.tag.id
  dies : T.last f.tag.id < f.tag.death ∧ f.tag.death ≤ m
  located : Here T f.tag.id f.tag.witness
  place : 0 ≤ f.tag.label.bottom ∧ f.tag.label.bottom + X.height f.tag.id ≤ R ∧
    f.tag.label.bottom + X.height f.tag.id ≤ f.tag.label.edge
  walls : f.tag.label.u/2^154 ≤ f.tag.label.bottom ∧
    f.tag.label.bottom ≤ f.tag.label.u ∧ f.tag.label.edge ≤ 2*X.height f.tag.id
  value : 0 ≤ f.tag.label.u ∧ f.tag.label.u ≤ e.slack
  thin : 9*f.tag.label.u ≤ X.height f.tag.id
  attained : e.t = f.tag.witness → e.slack = f.tag.label.u ∧ ∃ d ∈ e.tall,
    close X M d.id f.tag.id ∧ r X d.id - X.height f.tag.id = f.tag.label.u
  started : f.tag.birth = e.t → f.before.left = (if e.t = 0 then none else some (e.t-1)) ∧
    (0 < e.t → reaches X f.tag.id e.previous)
  stopped : f.tag.death = e.t+1 → f.after.right = (if e.t+1 = m then none else some (e.t+1)) ∧
    (e.t+1 < m → reaches X f.tag.id e.following)
  active : f.tag.birth ≤ e.t ∧ e.t < f.tag.death
  update : Signal.Joins (fun _ => reaches X f.tag.id e.reading) e.t f.before f.after
  head : e.t = T.first f.tag.id → f.reply = f.tag.head
  tail : e.t = T.last f.tag.id → f.reply = f.tag.tail
  outside : ¬Here T f.tag.id e.t → ¬reaches X f.tag.id e.reading

instance [DecidableEq ι] : Decidable (f.Valid T R M e) := decidable_of_iff _ (Crossing.valid_iff ..).symm

@[mk_iff] structure Frame.Fits : Prop where
  different : f.tag.id ≠ d.id
  split : Here T f.tag.id e.t → f.tag.label.bottom + X.height f.tag.id ≤ d.label.main
  slack : Here T f.tag.id e.t → close X M d.id f.tag.id → e.slack ≤ r X d.id - X.height f.tag.id

instance [DecidableEq ι] : Decidable (e.Fits T M d f) := decidable_of_iff _ (Frame.fits_iff ..).symm

def Frame.Stacked :=
  (f.tag.id = z.tag.id → f = z) ∧
  (f.tag.id ≠ z.tag.id → Here T f.tag.id e.t → Here T z.tag.id e.t →
    (f.tag.label.bottom + X.height f.tag.id ≤ z.tag.label.bottom ∨
      z.tag.label.bottom + X.height z.tag.id ≤ f.tag.label.bottom) ∧
    (M.query → X.height f.tag.id ≤ X.height z.tag.id → X.height f.tag.id ≤ z.tag.label.u/2^100))

instance [DecidableEq ι] : Decidable (e.Stacked T M f z) := by unfold Frame.Stacked; exact instDecidableAnd

@[mk_iff] structure Frame.Valid : Prop where
  time : e.t < m
  limit : e.slack ≤ R
  single : e.tall.card ≤ 1
  gap : e.tall = ∅ → e.slack = R ∧ e.reading = none
  tall : ∀ d ∈ e.tall, d.Valid T R M e
  floor : ∀ f ∈ e.floor, f.Valid T R M e
  fits : ∀ d ∈ e.tall, ∀ f ∈ e.floor, e.Fits T M d f
  stacked : ∀ f ∈ e.floor, ∀ z ∈ e.floor, e.Stacked T M f z

instance [DecidableEq ι] : Decidable (e.Valid T R M) := decidable_of_iff _ (Frame.valid_iff ..).symm

end Scene
end SAP.Quantitative.Saturation
