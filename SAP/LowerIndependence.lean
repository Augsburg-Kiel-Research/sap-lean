/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerCube

@[expose] public section

/-! # Exact four-query statistics from independent edge and noise samples -/

namespace SAP.Lower.Game
open Sampler Cube
noncomputable section

variable {E U V L : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype L]
    [DecidableEq U] [DecidableEq L] (G : Game E U V L) (Δ s : ℕ)

abbrev Trial (u : U) := G.Fiber u × (L → Noise s)

theorem conditional (a : Finset ℕ) (φ : (Fin 4 → ℝ) → ℝ) :
    (avg fun r => φ (fun j => Enumeration.indicator a (G.question Δ s r j))) =
    ∑ u, G.mass (G.weight Δ) u * avg fun z : L → Atom =>
      avg fun p : Fin 4 → G.Trial s u =>
        φ (fun j => G.observed s a (p j).1.val (input z j) (p j).2) := by
  let g := fun (u : U) (v : Fin 4 → G.Fiber u) (y : Draw L s) =>
    φ (fun j => G.observed s a (v j).val (input y.1 j) (y.2 j))
  simp only [G.question_eq]
  refine (G.outcomes_avg Δ s g).trans ?_
  refine Finset.sum_congr rfl fun u _ => congrArg (G.mass (G.weight Δ) u * ·) ?_
  simp only [g,avg.prod (A := L → Atom) (B := Fin 4 → L → Noise s)]
  rw [avg.swap]
  exact avg.congr fun z =>
    avg.two_samples (fun (v : Fin 4 → G.Fiber u) (n : Fin 4 → L → Noise s) =>
      φ (fun j => G.observed s a (v j).val (input z j) (n j)))

theorem rejection (a : Finset ℕ) :
    ∑ u, G.mass (G.weight Δ) u * reject (G.fLeft s a u) = (G.list Δ s).R a := by
  unfold list
  rw [Enumeration.rejection_eq,G.conditional Δ s a (fun x => ∏ j, x j)]
  refine Finset.sum_congr rfl fun u _ => congrArg (G.mass (G.weight Δ) u * ·) ?_
  refine avg.congr fun z => ?_
  rw [avg.independent (fun j (p : G.Trial s u) =>
    G.observed s a p.1.val (input z j) p.2)]
  exact Finset.prod_congr rfl fun j _ => G.fLeft_eq s a u (input z j)

theorem mean_eq (a : Finset ℕ) :
    ∑ u, G.mass (G.weight Δ) u * mean (G.fLeft s a u) = (G.list Δ s).μ a := by
  unfold list
  rw [Enumeration.mean_eq,G.conditional Δ s a avg]
  refine Finset.sum_congr rfl fun u _ => congrArg (G.mass (G.weight Δ) u * ·) ?_
  refine avg.congr fun z => ?_
  rw [avg.swap (fun (p : Fin 4 → G.Trial s u) j =>
    G.observed s a (p j).1.val (input z j) (p j).2)]
  refine avg.congr fun j => ?_
  rw [G.fLeft_eq]
  cases isEmpty_or_nonempty (G.Trial s u) with
  | inl he =>
    have : IsEmpty (Fin 4 → G.Trial s u) := ⟨fun p => he.false (p j)⟩
    simp [avg]
  | inr he =>
    exact (avg.coordinate j (fun p : G.Trial s u => G.observed s a p.1.val (input z j) p.2)).symm

end
end SAP.Lower.Game
