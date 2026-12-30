/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerCondition

@[expose] public section

/-! # The row functions after noise -/

namespace SAP.Lower
open Sampler
noncomputable section

abbrev Cube (L : Type) := L → Bool

namespace Cube
variable {L : Type} [Fintype L] [DecidableEq L] {s : ℕ}

def input (z : L → Atom) (j : Fin 4) : Cube L :=
  fun i => decide (Column.bit (column (z i)) j = 1)

def perturb (y : Cube L) (n : L → Noise s) : Cube L :=
  fun i => if resampled (n i) then decide (fresh (n i).2 = 1) else y i

def permute (π : L ≃ L) (y : Cube L) : Cube L := y ∘ π.symm

def smooth (s : ℕ) (g : Cube L → ℝ) (y : Cube L) : ℝ :=
  avg fun n : L → Noise s => g (perturb y n)

def mean (f : Cube L → ℝ) : ℝ :=
  avg fun z : L → Atom => avg fun j => f (input z j)

def reject (f : Cube L → ℝ) : ℝ :=
  avg fun z : L → Atom => ∏ j, f (input z j)

omit [Fintype L] [DecidableEq L] in
theorem read_eq (z : L → Atom) (n : Fin 4 → L → Noise s) (j : Fin 4) :
    (fun i => decide (Sampler.read (z,n) j i = 1)) = perturb (input z j) (n j) := by
  ext i
  by_cases h : resampled (n j i) <;> simp [Sampler.read,noisy,perturb,input,h]

theorem smooth_perm (π : L ≃ L) (g : Cube L → ℝ) (y : Cube L) :
    (avg fun n : L → Noise s => g (permute π (perturb y n))) =
    smooth s g (permute π y) := by
  exact avg.equiv (π.arrowCongr (Equiv.refl (Noise s)))
    (fun n => g (perturb (permute π y) n))

end Cube

namespace Game
open Cube
variable {E U V L : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype L]
    [DecidableEq U] [DecidableEq L] (G : Game E U V L) (Δ s : ℕ)

def response (a : Finset ℕ) (v : V) (y : Cube L) :=
  Enumeration.indicator a (v,y)

def fLeft (a : Finset ℕ) (u : U) (y : Cube L) :=
  avg fun e : G.Fiber u => smooth s (response a (G.right e.val)) (permute (G.perm e.val) y)

def observed (a : Finset ℕ) (e : E) (y : Cube L) (n : L → Noise s) :=
  response a (G.right e) (permute (G.perm e) (perturb y n))

omit [Fintype E] [Fintype U] [DecidableEq U] in
theorem observed_avg (a : Finset ℕ) (e : E) (y : Cube L) :
    (avg fun n => G.observed s a e y n) =
    smooth s (response a (G.right e)) (permute (G.perm e) y) :=
  smooth_perm _ _ _

omit [Fintype U] in
theorem fLeft_eq (a : Finset ℕ) (u : U) (y : Cube L) :
    G.fLeft s a u y =
    avg fun p : G.Fiber u × (L → Noise s) => G.observed s a p.1.val y p.2 := by
  rw [avg.prod]
  exact avg.congr fun e => (G.observed_avg s a e.val y).symm

omit [Fintype U] in
theorem fLeft_bounds (a : Finset ℕ) (u : U) (y : Cube L) :
    0 ≤ G.fLeft s a u y ∧ G.fLeft s a u y ≤ 1 := by
  rw [G.fLeft_eq]
  exact avg.unit fun p => by
    unfold observed response Enumeration.indicator
    split <;> simp

omit [Fintype U] in
theorem question_eq (a : Finset ℕ) (r : G.Outcome Δ s) (j : Fin 4) :
    Enumeration.indicator a (G.question Δ s r j) =
    G.observed s a (G.row Δ r.1 j) (input r.2.1 j) (r.2.2 j) := by
  unfold observed
  rw [←read_eq r.2.1 r.2.2 j]
  rfl

end Game
end
end SAP.Lower
