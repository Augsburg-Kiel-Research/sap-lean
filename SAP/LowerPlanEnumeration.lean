/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerPlanGadget
public import SAP.LowerGameYes

@[expose] public section

/-! # Computable numberings for the game experiment -/

namespace SAP.Lower
open Sampler

abbrev Numbering (A : Type) [Fintype A] := A ≃ Fin (Fintype.card A)

namespace Numbering
variable {A B : Type} [Fintype A] [Fintype B]

def byKey {X : Type} [LinearOrder X] (f : A → X) (h : Function.Injective f) : Numbering A :=
  let _ := LinearOrder.lift' f h
  (Fintype.orderIsoFinOfCardEq A rfl).toEquiv.symm

def index (k : ℕ) : Numbering (Fin k) := finCongr (Fintype.card_fin k).symm

def prod (a : Numbering A) (b : Numbering B) : Numbering (A × B) :=
  (Equiv.prodCongr a b).trans (finProdFinEquiv.trans (finCongr (by rw [Fintype.card_prod])))

def sum (a : Numbering A) (b : Numbering B) : Numbering (A ⊕ B) :=
  (Equiv.sumCongr a b).trans (finSumFinEquiv.trans (finCongr (by rw [Fintype.card_sum])))

def vector (k : ℕ) (a : Numbering A) : Numbering (Fin k → A) :=
  byKey (fun f => List.ofFn (fun i => (a (f i)).val)) (by
    intro f g h
    exact funext fun i => a.injective (Fin.ext (congrFun (List.ofFn_injective h) i)))

def bit : Numbering Bool := finTwoEquiv.symm.trans (finCongr (by simp))
def unit : Numbering Unit := finOneEquiv.symm.trans (finCongr (by simp))
def atom : Numbering Atom := sum unit (prod (index 4) (index 5))
def coin : Numbering Coin := sum (index 2) (index 5)
def noise (s : ℕ) : Numbering (Noise s) := prod (index s) coin
def draw (l s : ℕ) : Numbering (Draw (Fin l) s) :=
  prod (vector l atom) (vector 4 (vector l (noise s)))

end Numbering

namespace Plan

variable {Ω X : Type} [Fintype Ω] [Fintype X] (q : Ω → Fin 4 → X)
    (e : Numbering Ω) (c : Numbering X)

def experiment : Plan (Fintype.card (Ω × Fin 4)) (Fintype.card Ω) where
  point i :=
    let p := (Numbering.prod e (Numbering.index 4)).symm i
    (c (q p.1 p.2)).val
  rank i := e ((Numbering.prod e (Numbering.index 4)).symm i).1
  size := by simp [Nat.mul_comm]

noncomputable def experiment_spec :
    (experiment q e c).Represents (Enumeration.tests q) where
  cells := (Numbering.prod e (Numbering.index 4)).symm.trans (Fintype.equivFin _)
  tests := (Fintype.equivFin Ω).symm.trans e
  points i j := by
    have hc : ∀ a b, (c a).val = (c b).val ↔ Enumeration.code a = Enumeration.code b := by
      intro a b
      exact ⟨fun h => congrArg Enumeration.code (c.injective (Fin.ext h)),
        fun h => congrArg (fun z => (c z).val) ((Fintype.equivFin X).injective (Fin.ext h))⟩
    simp only [experiment,Enumeration.tests,Equiv.trans_apply,Equiv.symm_apply_apply,hc]
  ranks i := by
    simp only [experiment,Enumeration.tests,Equiv.trans_apply,Equiv.symm_apply_apply]

end Plan

namespace Game

abbrev Table (e u v l : ℕ) := Game (Fin e) (Fin u) (Fin v) (Fin l)
variable {e u v l : ℕ} (G : Table e u v l) (s : ℕ)

def batchKey (x : G.Batch e) : List ℕ :=
  x.1.val :: x.2.1.val :: List.ofFn (fun j => (G.row e x j).val)

theorem batchKey_inj : Function.Injective G.batchKey := by
  rintro ⟨i,k,r⟩ ⟨j,t,y⟩ h
  have he : i = j := Fin.ext (List.cons.inj h).1
  subst j
  obtain ⟨ht,hy⟩ := List.cons.inj (List.cons.inj h).2
  have h₁ : k = t := Fin.ext ht
  have h₂ : r = y := funext fun a => Subtype.ext (Fin.ext (congrFun (List.ofFn_injective hy) a))
  rw [h₁,h₂]

def enumerate : Numbering (G.Outcome e s) :=
  Numbering.prod (Numbering.byKey G.batchKey G.batchKey_inj) (Numbering.draw l s)

def points (v l : ℕ) : Numbering (Point (Fin v) (Fin l)) :=
  Numbering.prod (Numbering.index v) (Numbering.vector l Numbering.bit)

def plan := Plan.experiment (G.question e s) (G.enumerate s) (points v l)

noncomputable def plan_spec : (G.plan s).Represents (G.list e s) :=
  Plan.experiment_spec _ _ _

end Game
end SAP.Lower
