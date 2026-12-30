/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimStack

@[expose] public section

/-! # Folding a list of band matrices in reverse order -/
namespace SAP.Runtime
open Quantitative Quantitative.Trim
open scoped Low
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

namespace Low
variable {Ω Γ : Type 1} {R S W B : Type} [Code R] [Code S] [Code W] [Code B]
    {e : Ω → R} {P : Ω → Book S W}
    {a b : ∀ x, (P x).σ} {l r : Ω → ℚ}
    {i : ∀ x, (P x).D.Label} {v w : ∀ x, (P x).W}
    {p q : ∀ x, (P x).Piece} {M N : ∀ x, (P x).Matrix}
    {V : Ω → Finset ℚ} {n : Ω → ℤ} {roof : Ω → ℚ}

variable {k : Ω → ℕ} {ns : Ω → List ℤ} {F : ∀ x, ℤ → (P x).Matrix}
open Trim.Matrix

theorem HasBook.stackZero (h : HasBook e P) (hr : Runs e roof) (hl : Runs e ns)
    (F : ∀ x, ℤ → (P x).Matrix) :
    Runs e (fun x => (P x).stack (roof x) (F x) (ns x) 0) :=
  h.gap (.const 0) (run_ceiling hr hl (.const 0))

theorem HasMatrices.next (h : HasMatrices e P (fun x => (ns x).map (F x)))
    (hk : Runs e k) (lt : ∀ x, k x < (ns x).reverse.length) :
    HasMatrix e P (fun x => F x ((ns x).reverse[k x]'(lt x))) := by
  apply ((Runs.reverse h |>.atIndex hk).getD (.const [])).congr
  intro x
  rw [← List.map_reverse,← List.map_reverse,List.getElem?_map,List.getElem?_map,
    List.getElem?_eq_getElem (lt x)]
  rfl

theorem HasBook.stackStep (h : HasBook e P) (hr : Runs e roof) (hl : Runs e ns)
    (hf : HasMatrices e P (fun x => (ns x).map (F x))) (hk : Runs e k)
    (lt : ∀ x, k x < (ns x).reverse.length)
    (ht : Runs e (fun x => (P x).stack (roof x) (F x) (ns x) (k x))) :
    Runs e (fun x => (P x).stack (roof x) (F x) (ns x) (k x+1)) := by
  have hh := hr.high (hl.reverse.get hk lt)
  have hc := run_ceiling hr hl (hk.plus (.const 1))
  have hm : HasMatrix e P (fun x => (P x).layer (roof x) (F x) (ns x) (k x)) := ht
  have hb := h.merge hm (hf.next hk lt)
  apply ((hh.lt hc).branch (h.merge hb (h.gap hh hc)) hb).congr
  intro x
  rw [Book.stack,Book.layer_succ _ _ _ _ (lt x)]
  dsimp only
  split <;> rfl

theorem HasBook.chain (h : HasBook e P) (hr : Runs e roof) (hl : Runs e ns)
    (hf : HasMatrices e P (fun x => (ns x).map (F x)))
    (hs : ∀ x, ns x ≠ [] → Steps (roof x) (roof x) (ns x))
    (hp : ∀ x, (P x).Prepared (roof x) (F x) (ns x)) :
    HasMatrix e P (fun x => Trim.Matrix.chain (P x).survey (P x).D.X
      (roof x) (F x) (ns x) (roof x)) := by
  let c := fun x => (P x).stack (roof x) (F x) (ns x)
  let t := fun x => (ns x).length
  have hi := h.stackZero hr hl F
  have hb := hi.size.add (h.matrixSize ((Turing.MultiTapeTM.PolyBounded.const
    (bits (0:ℚ))).add hf.size))
  have hh : Runs e (fun x => c x (t x)) := by
    refine Runs.iter hl.count c hi ?_ hb (fun x i hi =>
      (P x).stack_size _ _ _ (hs x) (hp x) i hi)
    exact (h.pull Lap.w (Runs.input (iterInput e t c)).fst.fst).stackStep
      (F := fun u => F u.w) hr.outer hl.outer hf.outer Runs.num
      (fun u => by rw [List.length_reverse]; exact u.lt) Runs.prev
  apply hh.congr
  intro x
  rw [show t x = (ns x).length from rfl,show c x =
    (P x).stack (roof x) (F x) (ns x) from rfl,Book.stack,Book.layer,strip_last,ceiling_last]

end Low
end SAP.Runtime
