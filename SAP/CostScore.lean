/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBook

@[expose] public section

namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}
variable {Ω : Type*} {R : Type} [Code R] [Code S] [Code J] [Code H]
    {e : Ω → R} {P : Ω → Book S J H}

abbrev HasLine (e : Ω → R) (P : Ω → Book S J H) (r : ∀ x, Planner.Row (P x).σ) :=
  Runs e (fun x => (P x).line (r x))

abbrev HasCard (e : Ω → R) (P : Ω → Book S J H) (a : ∀ x, (P x).Choice) :=
  Runs e (fun x => (P x).card (a x))

abbrev HasMenu (e : Ω → R) (P : Ω → Book S J H) (m : ∀ x, (P x).Move) :=
  Runs e (fun x => (P x).menu (m x))

abbrev HasFrame (e : Ω → R) (P : Ω → Book S J H) (m : ∀ x, (P x).Round) :=
  Runs e (fun x => (P x).frame (m x))

variable [DecidableEq S] {r : ∀ x, Planner.Row (P x).σ} {a : ∀ x, (P x).Choice}

omit [Code J] [Code H] in
theorem HasLine.read (h : HasLine e P r) {s : ∀ x, (P x).σ}
    (k : Runs e (fun x => (P x).key (s x))) :
    Runs e (fun x => Planner.read (r x) (s x)) :=
  ((h.lookup k).getD (.const 0)).congr fun _ => Book.read_line _ _ _

theorem HasCard.price (h : HasCard e P a) (k : HasLine e P r) :
    Runs e (fun x => score (r x) (a x)) := by
  have ht := k.read (s := fun x => (a x).next true) h.snd.fst.fst
  have hf := k.read (s := fun x => (a x).next false) h.snd.fst.snd
  exact h.fst.fst.add ((h.fst.snd.fst.mul ht).add (h.fst.snd.snd.mul hf))

theorem HasFrame.get {m : ∀ x, (P x).Round} (h : HasFrame e P m) {s : ∀ x, (P x).σ}
    (k : Runs e (fun x => (P x).key (s x))) :
    HasMenu e P (fun x => m x (s x)) := by
  apply ((h.lookup k).getD (.const [])).congr
  intro x
  rw [Book.frame,get_value _ _ _ ((P x).cover _)]
  rfl

omit [DecidableEq S] [Code S] [Code J] [Code H] in
theorem maximize {I : Ω → Type} {A : Type} [Code A] [Inhabited A]
    {l : ∀ x, List (I x)} {f : ∀ x, I x → A}
    (h : Scan e l f) (v : ∀ x, I x → ℚ)
    (k : Runs (Runtime.read l e f) (fun u => v u.w u.item)) (a : ∀ x, I x)
    (ok : ∀ x, ∃ t, ((l x).filter fun i => decide (∀ j ∈ l x, v x j ≤ v x i)) = a x :: t) :
    Runs e (fun x => f x (a x)) := by
  let d := Runtime.read l e f
  let p := fun x i => decide (∀ j ∈ l x, v x j ≤ v x i)
  have hc : Scan d (fun u => l u.w) (fun u => v u.w) := (h.map v k).capture
  have hp : Runs d (fun u => p u.w u.item) := by
    apply hc.forallMem (fun u j => v u.w j ≤ v u.w u.item)
    exact (Runs.item _ _ _).le k.capture
  apply ((h.filter p hp).headD (.const default)).congr
  intro x
  obtain ⟨t,ht⟩ := ok x
  change (((l x).filter (p x)).map (f x)).headD default = _
  rw [show (l x).filter (p x) = _ from ht]
  rfl

variable [Inhabited S] [Inhabited H] {m : ∀ x, (P x).Move}

theorem HasMenu.elect (h : HasMenu e P m) (k : HasLine e P r) :
    HasCard e P (fun x => winner (r x) (m x)) := by
  let l := fun x => leaves (m x)
  let d := Runtime.read l e (fun x => (P x).card)
  have hl : Scan e l (fun x => (P x).card) := h
  have ha : HasCard d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hr : HasLine d (fun u => P u.w) (fun u => r u.w) := k.capture
  exact maximize hl (fun x => score (r x)) (ha.price hr) _ (fun x => elected (r x) (m x))

theorem HasMenu.price (h : HasMenu e P m) (k : HasLine e P r) :
    Runs e (fun x => Planner.price (r x) (m x)) :=
  ((h.elect k).price k).congr fun _ => winner_value _ _

end SAP.Runtime.Policy
