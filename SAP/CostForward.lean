/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostDecide

@[expose] public section

/-! The whole deterministic policy, including all tie and bit choices,
on a binary multitape machine. -/
namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}
variable {Ω : Type*} {R : Type} [Code R] [Code S] [Code J] [Code H]
    {e : Ω → R} {P : Ω → Book S J H}

variable [DecidableEq S] [Inhabited S] [Inhabited H]

theorem Available.row (g : Available e P) {n : Ω → ℕ} (h : Runs e n) :
    HasLine e P (fun x => (((P x).rows).drop (n x)).headD []) := by
  apply ((g.backward.tail.drop h).headD (.const [])).congr
  intro x
  dsimp only [Book.table,Book.rows]
  rw [← List.map_tail,← List.map_drop]
  cases ((build (P x).terminal (P x).states (P x).stages).tail.drop (n x)) <;> rfl

variable [DecidableEq J] {s : ∀ x, (P x).σ}

theorem Available.forward (g : Available e P) (hs : Runs e (fun x => (P x).key (s x))) :
    HasHistory e P (fun x => (P x).path (s x)) := by
  let l := fun x => (P x).stages
  let store := fun x (u : List (P x).Round) => ((P x).prefixPath (s x) u).map (P x).record
  let d := stepInput l e (fun x => (P x).frame) store
  have hn : Runs d (fun u => store u.w (u.seen ++ [u.item])) := by
    have hu : Available d (fun u => P u.w) := g.reindex Tick.w (Runs.input _).fst.fst
    have hm : HasFrame d (fun u => P u.w) (fun u => u.item) := Runs.current
    have hc : HasHistory d (fun u => P u.w)
        (fun u => (P u.w).prefixPath (s u.w) u.seen) := Runs.before
    have he : Runs d (fun u => u.seen.length) :=
      (Scan.count hc).congr fun _ => Book.path_length _ _ _
    have ha := hm.play (hu.row he) hu hc (s := fun u => s u.w) hs.prior
    apply (ha.cons hc).congr
    intro u
    dsimp only [store]
    rw [Book.path_snoc]
    rfl
  exact g.steps.fold store (.const []) hn g.pathSize (fun x _ hl => (P x).path_bits hl (s x))

theorem Available.payloads (g : Available e P) (hs : Runs e (fun x => (P x).key (s x))) :
    Runs e (fun x => ((P x).path (s x)).map fun p => (P x).payload p.1) :=
  Scan.map (g.forward (s := s) hs) (fun x p => (P x).payload p.1)
    (Runs.item _ _ _).fst.snd.snd.snd

end SAP.Runtime.Policy
