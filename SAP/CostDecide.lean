/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostMoments

@[expose] public section

/-! Compute the chosen alternative, then decide which of its two
continuations to follow. -/
namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}
variable {Ω : Type*} {R : Type} [Code R] [Code S] [Code J] [Code H]
    {e : Ω → R} {P : Ω → Book S J H}

variable [DecidableEq S] [DecidableEq J] {l : ∀ x, (P x).History}
    {a : ∀ x, (P x).Choice} {r : ∀ x, Planner.Row (P x).σ}

omit [DecidableEq S] [DecidableEq J] in
theorem HasCard.next (h : HasCard e P a) (d : Bool) :
    Runs e (fun x => (P x).key ((a x).next d)) := by
  cases d
  · exact h.snd.fst.snd
  · exact h.snd.fst.fst

theorem HasCard.trial (h : HasCard e P a) (k : HasLine e P r) (g : Available e P)
    (hl : HasHistory e P l) (d : Bool) :
    Runs e (fun x => Planner.trial (P x).η (P x).cost (r x)
      ((P x).weights (l x)) (a x) d) := by
  have hc : HasHistory e P (fun x => (a x,d)::l x) :=
    Scan.cons hl (i := fun x => (a x,d)) (h.pair (.const d))
  apply ((k.read (s := fun x => (a x).next d) (h.next d)).sub
    (g.cost.mul (hc.penalty g.coords))).congr
  intro x
  simp only [Planner.trial,Book.weights_cons]

theorem HasCard.bit (h : HasCard e P a) (k : HasLine e P r) (g : Available e P)
    (hl : HasHistory e P l) :
    Runs e (fun x => Planner.bit (P x).η (P x).cost (r x)
      ((P x).weights (l x)) (a x)) :=
  ((Runs.const 0).lt h.fst.snd.fst).conj
    ((h.trial k g hl false).le (h.trial k g hl true))

variable [Inhabited S] [Inhabited H]
theorem HasFrame.play {m : ∀ x, (P x).Round} (h : HasFrame e P m) (k : HasLine e P r)
    (g : Available e P) (hl : HasHistory e P l) {s : ∀ x, (P x).σ}
    (hs : Runs e (fun x => (P x).key (s x))) :
    HasPlay e P (fun x => (P x).play (s x) (m x) (r x) (l x)) := by
  have hm := h.get (s := fun x => (P x).here (s x) (l x)) (hl.here (s := s) hs)
  have hc := hm.elect k
  exact hc.pair (hc.bit k g hl)

end SAP.Runtime.Policy
