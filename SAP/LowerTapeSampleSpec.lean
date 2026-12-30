/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeSampleTime

@[expose] public section

/-! # Every outcome occurs once in the encoded test list -/

namespace SAP.Lower.Tape
open Sampler Game
noncomputable section

def tuple {α : Type} : Four α ≃ (Fin 4 → α) where
  toFun x := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  invFun x := (x 0,x 1,x 2,x 3)
  left_inv _ := rfl
  right_inv x := by
    apply funext
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩

def Cover.cross {I J X Y : Type} {f : I → X} {g : J → Y} {xs : List X} {ys : List Y}
    (c : Cover f xs) (d : Cover g ys) :
    Cover (fun i : I × J => (f i.1,g i.2)) (Tape.cross xs ys) :=
  c.prod (g := fun a => ys.map (fun b => (a,b)))
    (h := fun i j => (f i,g j)) (fun i => d.map (fun b => (f i,b)))

def Cover.four {I X : Type} {f : I → X} {xs : List X} (c : Cover f xs) :
    Cover (fun i : Fin 4 → I => tuple.symm (f ∘ i)) (Tape.four xs) :=
  (c.cross (c.cross (c.cross c))).reindex tuple _ (fun _ => rfl)

variable {e u v l : ℕ} (G : Table e u v l)

def star (a : Fin u) := List.ofFn fun i : Fin (G.degree a) =>
  showEdge G ((Numbering.byKey (fun j : G.Fiber a => j.val) Subtype.val_injective).symm i).val

def edges (a : Fin u) : Cover (fun j : G.Fiber a => showEdge G j.val) (star G a) :=
  (Cover.ofFn _).reindex
    (Numbering.byKey (fun j : G.Fiber a => j.val) Subtype.val_injective).symm _ (fun _ => rfl)

theorem describe_length : (describe G).flatten.length = e := by
  let c : Cover (fun z : Σ a, G.Fiber a => showEdge G z.2.val)
      ((describe G).flatMap id) := (Cover.ofFn (star G)).sigma
    (B := G.Fiber) (g := id) (h := fun a j => showEdge G j.val) (edges G)
  rw [List.flatten_eq_flatMap,c.length,Fintype.card_congr (Equiv.sigmaFiberEquiv G.left),Fintype.card_fin]

def showBatch (z : G.Batch e) : Four (Edge l) :=
  tuple.symm (fun j => showEdge G (G.row e z j))

def blocks (a : Fin u) : Cover
    (fun z : Fin (mult e (G.degree a)) × (Fin 4 → G.Fiber a) => showBatch G ⟨a,z⟩)
    (block e (star G a)) := by
  rw [block,show (star G a).length = G.degree a from (edges G a).length]
  exact (Cover.ofRange _).prod (g := fun _ => four (star G a))
    (h := fun i j => showBatch G ⟨a,i,j⟩) (fun _ => (edges G a).four)

def batches_spec : Cover (showBatch G) (batches (describe G)) := by
  rw [batches,describe_length]
  exact (Cover.ofFn (star G)).sigma
    (B := fun a => Fin (mult e (G.degree a)) × (Fin 4 → G.Fiber a))
    (g := block e) (h := fun a z => showBatch G ⟨a,z⟩) (blocks G)

def draws_spec (l s : ℕ) : Cover id (draws l s) :=
  (Cover.ofFn (Numbering.draw l s).symm).reindex (Numbering.draw l s).symm _ (fun _ => rfl)

def sample_spec (s : ℕ) :
    Cover (fun r : G.Outcome e s => List.ofFn (fun j => encodePoint (G.question e s r j)))
      (sample s (describe G)) := by
  let c := (batches_spec G).prod (g := fun x => (draws l s).map (trial x))
    (h := fun z d => trial (showBatch G z) d) (fun z => (draws_spec l s).map (trial (showBatch G z)))
  refine c.change _ ?_
  intro r
  simp only [List.ofFn_succ,List.ofFn_zero]
  rfl

end
end SAP.Lower.Tape
