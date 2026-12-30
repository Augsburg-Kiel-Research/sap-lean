/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerStatistics

@[expose] public section

/-! # Conditioning the uniform list on the left vertex -/

namespace SAP.Lower
open Finset
noncomputable section

theorem avg.count {A : Type} [Fintype A] (g : A → ℝ) :
    (Fintype.card A : ℝ) * avg g = ∑ a, g a := by
  by_cases ha : Fintype.card A = 0
  · have := Fintype.card_eq_zero_iff.mp ha
    simp
  · unfold avg;field_simp

namespace Game

variable {E U V L : Type} [Fintype E] [Fintype U] [Fintype L]
    [DecidableEq U] [DecidableEq L] (G : Game E U V L) (Δ s : ℕ)

omit [Fintype L] [DecidableEq L] in
theorem mass_formula (u : U) : G.mass (G.weight Δ) u =
    ((G.degree u : ℝ) * (perEdge Δ (G.degree u) : ℝ)) * (Fintype.card (G.Batch Δ) : ℝ)⁻¹ := by
  unfold mass
  rw [sum_subtype _ (F := inferInstanceAs (Fintype (G.Fiber u))) (p := fun e => G.left e = u) (fun _ => by simp)]
  have he : ∀ i : G.Fiber u, G.left i.val = u := fun i => i.property
  simp only [weight,he,sum_const,card_univ,nsmul_eq_mul,div_eq_mul_inv,degree,mul_assoc]

omit [Fintype L] [DecidableEq L] in
theorem mass_avg (u : U) (g : E → ℝ) : G.mass (G.weight Δ) u * (avg fun e : G.Fiber u => g e.val)
    = ∑ e with G.left e = u, G.weight Δ e * g e := by
  rw [G.mass_formula,sum_subtype _ (F := inferInstanceAs (Fintype (G.Fiber u))) (p := fun e => G.left e = u) (fun _ => by simp)]
  have he : ∀ i : G.Fiber u, G.left i.val = u := fun i => i.property
  simp only [weight,he,←mul_sum,div_eq_mul_inv]
  rw [←avg.count (fun i : G.Fiber u => g i.val)]
  unfold degree
  ring

omit [Fintype L] [DecidableEq L] in
theorem batch_avg (g : (u : U) → (Fin 4 → G.Fiber u) → ℝ) :
    (avg fun x : G.Batch Δ => g x.1 x.2.2) =
    ∑ u, G.mass (G.weight Δ) u * avg (g u) := by
  conv_lhs => unfold avg
  rw [Fintype.sum_sigma,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type,G.mass_formula]
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,
    ← avg.count (g u)]
  rw [Fintype.card_fun,Fintype.card_fin]
  unfold perEdge degree
  push_cast
  ring

theorem outcomes_avg (g : (u : U) → (Fin 4 → G.Fiber u) → Sampler.Draw L s → ℝ) :
    (avg fun r : G.Outcome Δ s => g r.1.1 r.1.2.2 r.2) =
    ∑ u, G.mass (G.weight Δ) u * avg fun v => avg fun y => g u v y := by
  rw [avg.prod]
  exact G.batch_avg Δ (fun u v => avg (g u v))

end Game
end
end SAP.Lower
