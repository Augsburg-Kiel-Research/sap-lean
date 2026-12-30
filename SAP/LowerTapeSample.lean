/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeCover
public import SAP.LowerExplicit

@[expose] public section

/-! # Encoded adjacency lists and the explicit four-query experiment -/

namespace SAP.Lower.Tape
open Sampler Game Turing.MultiTapeTM

abbrev Edge (l : ℕ) := ℕ × Equiv.Perm (Fin l)
abbrev Source (l : ℕ) := List (List (Edge l))
abbrev Four (α : Type) := α × α × α × α
abbrev TestsList := List (List ℕ)

def permCode (l : ℕ) : Equiv.Perm (Fin l) ↪ List Bool :=
  ⟨fun p => encList encUnary (List.ofFn (fun i => (p i).val)),
    fun _ _ h => Equiv.ext fun i => Fin.ext (congrFun (List.ofFn_injective
      ((encList encUnary).injective h)) i)⟩

def edgeCode (l : ℕ) := encProd encUnary (permCode l)
def sourceCode (l : ℕ) := encList (encList (edgeCode l))
def fourCode {α : Type} (e : α ↪ List Bool) := encProd e (encProd e (encProd e e))
def testsCode := encList (encList encUnary)

def cross {α β : Type} (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

def four {α : Type} (xs : List α) : List (Four α) := cross xs (cross xs (cross xs xs))

variable {e u v l : ℕ}

def showEdge (G : Table e u v l) (i : Fin e) : Edge l := ((G.right i).val,G.perm i)

def describe (G : Table e u v l) : Source l := List.ofFn fun a : Fin u =>
  List.ofFn fun i : Fin (G.degree a) =>
    showEdge G ((Numbering.byKey (fun j : G.Fiber a => j.val) Subtype.val_injective).symm i).val

def encodePoint (p : Point (Fin v) (Fin l)) : ℕ :=
  Plan.key p.1.val (Numbering.vector l Numbering.bit p.2)

theorem encodePoint_inj : Function.Injective (encodePoint (v := v) (l := l)) := by
  intro x y he
  obtain ⟨h₁,h₂⟩ := Plan.key_unique he
  exact Prod.ext (Fin.ext h₁) ((Numbering.vector _ _).injective h₂)

def draws (l s : ℕ) : List (Draw (Fin l) s) :=
  List.ofFn (Numbering.draw l s).symm

def bitRank {s : ℕ} (d : Draw (Fin l) s) (j : Fin 4) (p : Equiv.Perm (Fin l)) :=
  Numbering.vector l Numbering.bit (fun i => decide (Sampler.read d j (p.symm i) = 1))

def ask {s : ℕ} (d : Draw (Fin l) s) (j : Fin 4) (edge : Edge l) :=
  Plan.key edge.1 (bitRank d j edge.2)

def trial {s : ℕ} (a : Four (Edge l)) (d : Draw (Fin l) s) :=
  [ask d 0 a.1,ask d 1 a.2.1,ask d 2 a.2.2.1,ask d 3 a.2.2.2]

def block (Δ : ℕ) (xs : List (Edge l)) : List (Four (Edge l)) :=
  (List.range (mult Δ xs.length)).flatMap fun _ => four xs

def batches (g : Source l) := g.flatMap (block g.flatten.length)

def sample (s : ℕ) (g : Source l) : TestsList :=
  (batches g).flatMap fun edges => (draws l s).map (trial edges)

end SAP.Lower.Tape
