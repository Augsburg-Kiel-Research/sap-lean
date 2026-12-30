/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimChain
public import SAP.RuntimeTrimParity

@[expose] public section

/-! # Dispatching the two chains and the option without tasks -/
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

open Tiny

theorem HasBook.parityChain (h : HasBook e P) (hv : Rationals e V)
    (hr : Runs e roof) (d : Bool)
    (hF : HasMatrices e P (fun x => (parity (V x) (roof x) d).map (F x)))
    (hs : ∀ x j, pow2 j ≤ roof x → Sound (P x).survey (P x).D.X (P x).test
      (roof x) (low j) (high (roof x) j) (F x j)) :
    HasMatrix e P (fun x => Trim.Matrix.chain (P x).survey (P x).D.X
      (roof x) (F x) (parity (V x) (roof x) d) (roof x)) := by
  have hh (x : Ω) (j : ℤ) (hj : j ∈ parity (V x) (roof x) d) : pow2 j ≤ roof x :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp ((Finset.mem_sort _).mp hj)).1).2
  apply h.chain hr (Runs.parity hv hr d) hF
  · intro x hn
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ hn
    exact steps _ _ _ ((positive j).le.trans (hh _ _ hj))
  · exact fun x j hj => hs _ _ (hh x j hj)

theorem HasBook.dispatch (h : HasBook e P) (hv : Rationals e V)
    (hr : Runs e roof) (ha : HasMark e P a) (hb : HasMark e P b)
    (hF : ∀ d : Bool, HasMatrices e P (fun x => (parity (V x) (roof x) d).map (F x)))
    (hs : ∀ x j, pow2 j ≤ roof x → Sound (P x).survey (P x).D.X (P x).test
      (roof x) (low j) (high (roof x) j) (F x j)) :
    HasPieces e P (fun x => Trim.Matrix.dispatch (P x).survey (P x).D.X
      (V x) (roof x) (F x) (a x) (b x)) := by
  have ht := fun d => HasMatrix.get (h.parityChain hv hr d (hF d) hs) ha hb
  apply Scan.append (h.blank (.const 0) hr ha hb)
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using
    Scan.append (ht true) (ht false)

end Low
end SAP.Runtime
