/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostForward

@[expose] public section

/-! Reading one component at a time covers both accepted labels and
selected arcs. No machine needs to encode arbitrary update functions. -/
namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}
variable {Ω : Type*} {R : Type} [Code R] [Code S] [Code J] [Code H]
    {e : Ω → R} {P : Ω → Book S J H}

variable {A : Type}

namespace Book
variable (B : Book S J H)

def answer (s : B.σ) (x : B.α) :=
  (plan B.η B.cost B.terminal B.states B.stages s x 0 (fun _ => 1)).1

def Emits (enc : B.α → List A) (f : H → List A) := ∀ m ∈ B.stages,
  ∀ t, ∀ a ∈ leaves (m t), ∀ d w, enc (a.remember d w) = f (B.payload a) ++ enc w

omit [Code S] [Code J] [Code H] in
theorem output (s : B.σ) (x : B.α) (enc : B.α → List A) (f : H → List A)
    (h : B.Emits enc f) (hi : enc x = []) :
    ((B.path s).map (fun p => B.payload p.1)).flatMap f = enc (B.answer s x) := by
  rw [answer,result]
  suffices hh : ∀ l : B.History, l ⊆ B.path s →
      (l.map (fun p => B.payload p.1)).flatMap f = enc (B.saved x l) from hh _ (by simp)
  intro l
  induction l with
  | nil => exact fun _ => hi.symm
  | cons p l ih =>
    intro hl
    obtain ⟨m,hm,t,ha⟩ := B.path_mem s (hl List.mem_cons_self)
    rw [List.map_cons,List.flatMap_cons,ih (fun _ he => hl (List.mem_cons_of_mem _ he))]
    exact (h m hm t p.1 ha p.2 (B.saved x l)).symm

end Book

variable [Code A] [DecidableEq S] [DecidableEq J] [Inhabited S] [Inhabited H]

theorem Available.output (g : Available e P) {s : ∀ x, (P x).σ}
    (hs : Runs e (fun x => (P x).key (s x))) (w : ∀ x, (P x).α)
    (enc : ∀ x, (P x).α → List A) (f : H → List A)
    (hf : Runs (fun i : H => i) f) (h : ∀ x, (P x).Emits (enc x) f)
    (hi : ∀ x, enc x (w x) = []) :
    Runs e (fun x => enc x ((P x).answer (s x) (w x))) := by
  apply ((g.payloads (s := s) hs).selectMany (fun _ => f) (Runs.slot.call hf.realize)).congr
  intro x
  exact (P x).output (s x) (w x) (enc x) f (h x) (hi x)

end SAP.Runtime.Policy
