/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedData

@[expose] public section

/-! Evaluating a single controller description, including the complementary gap of a tall task. -/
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

theorem HasMixItem.job (h : HasMixItem e P j) :
    HasJob e (fun x => (P x).D) (fun x => (j x).1) := h.fst

theorem HasMixItem.limit (h : HasMixItem e P j) (hp : HasMixed e P) :
    Runs e (fun x => (P x).C.limit (j x)) := hp.radius.min h.snd.fst

theorem HasMixItem.cut (h : HasMixItem e P j) (hp : HasMixed e P) :
    Runs e (fun x => Menu.cut (j x)) :=
  h.snd.snd.snd.cast.mul (((Runs.const Tiny.trial.γ).mul (h.limit hp)).div (.const 2))

theorem HasMixItem.tall (h : HasMixItem e P j) (hp : HasMixed e P) :
    Runs e (fun x => decide (Menu.tall (P x).D.X (P x).r (j x).1)) :=
  (h.job.room hp.schedule.data).le hp.radius

theorem HasMixItem.gap (h : HasMixItem e P j) (hp : HasMixed e P) (hd : Runs e d) :
    Runs e (fun x => Menu.gap (d x) (j x)) :=
  (hd.test.conj (h.tall hp)).branch ((h.limit hp).sub (h.cut hp)) (h.cut hp)

theorem HasMixItem.space (h : HasMixItem e P j) (hp : HasMixed e P) (hd : Runs e d) :
    Runs e (fun x => (P x).C.space (d x) (j x)) :=
  (h.gap hp hd).min (h.limit hp)

theorem HasMixItem.address (h : HasMixItem e P j) (hp : HasMixed e P) (hd : Runs e d) :
    Runs e (fun x => (P x).C.address (d x) (j x)) :=
  (hd.test.conj (h.tall hp).compl).branch
    ((h.job.room hp.schedule.data).sub (h.cut hp)) (h.cut hp)

theorem HasMixItem.witness (h : HasMixItem e P j) :
    Runs e (fun x => (P x).C.witness (j x)) := h.snd.snd.fst

theorem HasMixFrame.pick (h : HasMixFrame e P f) (hd : Runs e d) :
    HasMixPick e P (fun x => f x (d x)) := by
  apply (hd.test.branch h.snd h.fst).congr
  intro x
  dsimp only
  cases d x <;> rfl

theorem HasMixFrame.level (h : HasMixFrame e P f) (hp : HasMixed e P) (hd : Runs e d) :
    Runs e (fun x => (P x).C.levels (f x) (d x)) := by
  let c := read (fun x => (f x (d x)).toList) e (fun x => (P x).item)
  have hc : HasMixItem c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  exact HasMaybe.elim (h.pick hd) hp.radius (fun x => (P x).C.limit) (hc.limit hp.capture)

theorem HasMixFrame.free (h : HasMixFrame e P f) (hp : HasMixed e P) (hd : Runs e d) :
    Runs e (fun x => (P x).C.free (f x) (d x)) := by
  let c := read (fun x => (f x (d x)).toList) e (fun x => (P x).item)
  have hc : HasMixItem c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  exact HasMaybe.elim (h.pick hd) hp.radius (fun x => (P x).C.space (d x))
    (hc.space hp.capture hd.capture)

theorem HasMixFrame.scalar (h : HasMixFrame e P f) (hp : HasMixed e P) :
    Runs e (fun x => (P x).C.scalar (f x)) :=
  (h.level hp (.const false)).max (h.level hp (.const true))

theorem HasMixArc.time (h : HasMixArc e P b) :
    Runs e (fun x => (b x).1.val) := h.fst

theorem HasMixArc.frame (h : HasMixArc e P b) :
    HasMixFrame e P (fun x => (b x).2) := h.snd

end SAP.Runtime
