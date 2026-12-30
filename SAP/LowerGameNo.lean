/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGameYes

@[expose] public section

/-! # The No case under the row comparison and diagonal bounds -/

namespace SAP.Lower.Game
open Finset Sampler
noncomputable section

variable {E U V L : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype L]
    [DecidableEq U] [DecidableEq L] (G : Game E U V L) (Δ s : ℕ)

def weight (e : E) : ℝ := perEdge Δ (G.degree (G.left e)) / (Fintype.card (G.Batch Δ) : ℝ)

def High (α : ℚ) : Prop :=
  ∃ (a : U → L) (c : V → L),
    (∑ e, if G.vote a e ≠ c (G.right e) then (1:ℚ) else 0) ≤ α*Fintype.card E

def Low (β : ℝ) : Prop :=
  ∀ (a : U → L) (c : V → L),
    (∑ e, if G.vote a e = c (G.right e) then (1:ℝ) else 0) ≤ β*Fintype.card E

omit [Fintype V] [Fintype L] [DecidableEq L] in
theorem batch_pos (hu : ∀ u, G.degree u ≤ Δ) [Nonempty E] :
    0 < Fintype.card (G.Batch Δ) := by
  obtain ⟨e⟩ : Nonempty E := inferInstance
  have hd := (G.degree_pos e).trans_le (hu _)
  exact lt_of_lt_of_le (Nat.mul_pos (by positivity) Fintype.card_pos) (G.batch_bounds Δ hu).1

omit [Fintype V] [Fintype L] [DecidableEq L] in
theorem weight_nonneg (e : E) : 0 ≤ G.weight Δ e := by unfold weight; positivity

omit [Fintype V] [Fintype L] [DecidableEq L] in
theorem weight_sum (hu : ∀ u, G.degree u ≤ Δ) [Nonempty E] : ∑ e, G.weight Δ e = 1 := by
  have hp := G.batch_pos Δ hu
  unfold weight
  simp only [div_eq_mul_inv,←sum_mul,←Nat.cast_sum,←G.batch_card]
  exact mul_inv_cancel₀ (by positivity)

omit [Fintype V] [Fintype L] in
theorem weight_value (hu : ∀ u, G.degree u ≤ Δ) [Nonempty E]
    {β : ℝ} (hb : 0 ≤ β) (hlo : G.Low β) (a : U → L) (c : V → L) :
    G.value (G.weight Δ) a c ≤ 2*β := by
  have hp : (0 : ℝ) < Fintype.card (G.Batch Δ) := by exact_mod_cast G.batch_pos Δ hu
  have he : (Δ : ℝ)^3 * Fintype.card E ≤ Fintype.card (G.Batch Δ) := by
    exact_mod_cast (G.batch_bounds Δ hu).1
  apply (mul_le_mul_iff_left₀ hp).mp
  unfold value
  rw [sum_mul]
  calc
    _ ≤ ∑ e, 2*(Δ : ℝ)^3*(if G.vote a e = c (G.right e) then (1:ℝ) else 0) := by
      refine sum_le_sum fun e _ => ?_
      split
      · unfold weight
        rw [div_mul_cancel₀ _ hp.ne',mul_one]
        exact_mod_cast (mult_bounds (G.degree_pos e) (hu _)).2
      · simp
    _ ≤ _ := by
      rw [←mul_sum]
      linarith [mul_le_mul_of_nonneg_left (hlo a c) (show 0 ≤ (Δ : ℝ)^3 by positivity),
        mul_le_mul_of_nonneg_left he hb]

omit [Fintype V] in
theorem list_size (hu : ∀ u, G.degree u ≤ Δ) :
    Fintype.card (G.Outcome Δ s) ≤
      2*Δ^3*Fintype.card E * (21^Fintype.card L * ((s*7)^Fintype.card L)^4) := by
  unfold Outcome
  rw [Fintype.card_prod]
  refine Nat.mul_le_mul (G.batch_bounds Δ hu).2 (le_of_eq ?_)
  norm_num [Draw,Atom,Noise,Coin,Fintype.card_prod,Fintype.card_sum,Fintype.card_fun]

omit [Fintype V] in
theorem list_pos (hu : ∀ u, G.degree u ≤ Δ) [Nonempty E] (hs : 0 < s) :
    0 < Fintype.card (G.Outcome Δ s × Fin 4) := by
  have h := G.batch_pos Δ hu
  have : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  have : Nonempty (G.Batch Δ) := Fintype.card_pos_iff.mp h
  exact Fintype.card_pos

theorem game_no [Nonempty E] [Nonempty L] [DecidableEq V]
    (hu : ∀ u, G.degree u ≤ Δ) (hs : 0 < s)
    {ξ : ℚ} {β K H C η d : ℝ} {h : ℕ} {Q : ℝ → ℝ}
    (hb : 0 ≤ β) (hK : 0 ≤ K) (hC : 0 ≤ C) (hlo : G.Low β)
    (hq : (q₀ : ℝ) ≤ Q t) (hd : 0 ≤ d) (hu' : d ≤ slope)
    (ht : ∀ z, 0 ≤ z → z ≤ 1 → Q t + 4*(1-d)*(z-t) ≤ Q z)
    (hx : 8*η + C*(4^h * (K*√(2*β*K)) + H) ≤ 4*ξ)
    (A : ∀ a, Comparison G (G.weight Δ) Q K H C η h
       ((G.list Δ s).μ a) ((G.list Δ s).R a)) : (G.list Δ s).FullNo ξ :=
  (G.list Δ s).fullNo_of_queries (G.list_pos Δ s hu hs) (G.weight_nonneg Δ)
    (G.weight_sum Δ hu) hK hC (G.weight_value Δ hu hb hlo) hq hd hu' ht hx A

end
end SAP.Lower.Game
