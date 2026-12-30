/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedPair

@[expose] public section

/-! Reading the first explicit placement of each task by filtering the two controller labels. -/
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

namespace MixedCase
variable (P : MixedCase)
abbrev label := (Function.Embedding.refl Bool).prodMap P.item
def first (es : List P.Arc) (i : P.D.Label) :=
  (Controls.labels es).find? fun p => decide (P.C.label p.2 = i)
end MixedCase

abbrev HasMixRoute (e : Ω → R) (P : Ω → MixedCase) (es : ∀ x, List (P x).Arc) :=
  Scan e es (fun x => (P x).edge)

theorem HasMixRoute.labels (h : HasMixRoute e P es) :
    Scan e (fun x => Controls.labels (es x)) (fun x => (P x).label) := by
  let c := read es e (fun x => (P x).edge)
  let d := read (fun _ => [false,true]) c (fun _ i => i)
  have he : HasMixArc c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hf : HasMixFrame d (fun y => P y.w.w) (fun y => y.w.item.2) := he.frame.capture
  have hd : Runs d (fun y => y.item) := Runs.slot
  unfold Controls.labels
  apply Scan.bind h
  apply Scan.options (Runs.const [false,true]).records
  apply HasMaybe.map (hf.pick hd)
  exact hd.capture.pair (Runs.item _ _ _)

theorem HasMixRoute.first (h : HasMixRoute e P es) (hi : HasJob e (fun x => (P x).D) i) :
    HasMaybe e (fun x => (P x).label) (fun x => (P x).first (es x) (i x)) := by
  let c := read (fun x => Controls.labels (es x)) e (fun x => (P x).label)
  have hj : HasMixItem c (fun u => P u.w) (fun u => u.item.2) := (Runs.input c).snd.snd
  let p := fun x (a : Bool × (P x).Item) => decide ((P x).C.label a.2 = i x)
  have hs := Scan.filter h.labels p (hj.job.eq hi.capture)
  apply (hs.take (.const 1)).congr
  intro x
  have hh (l : List (Bool × (P x).Item)) :
      (l.take 1).map (P x).label = l.head?.toList.map (P x).label := by
    cases l <;> rfl
  dsimp only
  rw [hh,List.head?_filter]
  rfl

theorem HasMixRoute.addr (h : HasMixRoute e P es) (hp : HasMixed e P)
    (hi : HasJob e (fun x => (P x).D) i) :
    Runs e (fun x => (P x).C.addr (es x) (i x)) := by
  let c := read (fun x => ((P x).first (es x) (i x)).toList) e (fun x => (P x).label)
  have hj : HasMixItem c (fun u => P u.w) (fun u => u.item.2) := (Runs.input c).snd.snd
  have hd : Runs c (fun u => u.item.1) := (Runs.input c).snd.fst
  exact HasMaybe.elim (h.first hi) (.const 0) (fun x a => (P x).C.address a.1 a.2)
    (hj.address hp.capture hd)

end SAP.Runtime
