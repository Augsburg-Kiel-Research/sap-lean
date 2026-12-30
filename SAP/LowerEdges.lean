/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerSampler

@[expose] public section

/-! # Enumerating ordered edge tuples with rounded multiplicity -/

namespace SAP.Lower.Game
open Finset

def mult (Δ d : ℕ) := (Δ^3+d^3-1)/d^3
def perEdge (Δ d : ℕ) := mult Δ d*d^3

theorem mult_bounds {Δ d : ℕ} (hd : 0 < d) (hu : d ≤ Δ) :
    Δ^3 ≤ perEdge Δ d ∧ perEdge Δ d ≤ 2*Δ^3 := by
  have hp : 0 < d^3 := by positivity
  have hl := Nat.pow_le_pow_left hu 3
  have he := Nat.div_add_mod (Δ^3+d^3-1) (d^3)
  have hr := Nat.mod_lt (Δ^3+d^3-1) hp
  unfold perEdge mult
  simp only [Nat.mul_comm (_/_ : ℕ) (d^3)]
  have hsum : Δ^3+d^3-1+1 = Δ^3+d^3 := Nat.sub_add_cancel (by omega)
  generalize Δ^3+d^3-1 = r at *
  constructor <;> linarith [Nat.zero_le (r % d^3)]

variable {E U V L : Type} [Fintype E] [Fintype U] [DecidableEq U]
    (G : Game E U V L) (Δ : ℕ)

abbrev Fiber (u : U) := {e : E // G.left e = u}
def degree (u : U) := Fintype.card (G.Fiber u)

abbrev Batch := Σ u, Fin (mult Δ (G.degree u)) × (Fin 4 → G.Fiber u)

def row (x : G.Batch Δ) (j : Fin 4) : E := (x.2.2 j).val

omit [Fintype U] in
theorem degree_pos (e : E) : 0 < G.degree (G.left e) := by
  let : Nonempty (G.Fiber (G.left e)) := ⟨⟨e,rfl⟩⟩
  exact Fintype.card_pos

omit [Fintype U] in
theorem degree_bound (u : U) : G.degree u ≤ Fintype.card E := by
  unfold degree Fiber
  rw [Fintype.card_subtype]
  exact card_le_univ _

theorem batch_card : Fintype.card (G.Batch Δ) =
    ∑ e, perEdge Δ (G.degree (G.left e)) := by
  unfold Batch
  rw [Fintype.card_sigma,← Fintype.sum_fiberwise G.left]
  refine sum_congr rfl fun u _ => ?_
  have he : ∀ i : G.Fiber u, G.left i.val = u := fun i => i.property
  rw [Fintype.card_prod,Fintype.card_fin]
  simp only [Fintype.card_fin,Fintype.card_fun,he,sum_const,card_univ,
    smul_eq_mul,perEdge,degree]
  ring

theorem batch_sum (g : E → ℚ) (j : Fin 4) :
    (∑ x : G.Batch Δ, g (G.row Δ x j)) =
      ∑ e, (perEdge Δ (G.degree (G.left e)) : ℚ)*g e := by
  rw [Fintype.sum_sigma,← Fintype.sum_fiberwise G.left
    (fun e => (perEdge Δ (G.degree (G.left e)) : ℚ)*g e)]
  refine sum_congr rfl fun u _ => ?_
  have he : ∀ i : G.Fiber u, G.left i.val = u := fun i => i.property
  have hc : Fintype.card {k : Fin 4 // k ≠ j} = 3 := by
    rw [Fintype.card_subtype_compl]
    simp
  rw [Fintype.sum_prod_type]
  simp only [row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,he,←mul_sum]
  rw [sum_coord j (fun e : G.Fiber u => g e.val),Fintype.card_fun,hc]
  unfold perEdge degree
  push_cast
  ring

theorem batch_bounds (hu : ∀ u, G.degree u ≤ Δ) :
    Δ^3*Fintype.card E ≤ Fintype.card (G.Batch Δ) ∧
    Fintype.card (G.Batch Δ) ≤ 2*Δ^3*Fintype.card E := by
  rw [G.batch_card]
  have hb := fun e => mult_bounds (G.degree_pos e) (hu _)
  constructor
  · simpa [Nat.mul_comm] using sum_le_sum (s := univ) (fun e _ => (hb e).1)
  · simpa [Nat.mul_comm] using sum_le_sum (s := univ) (fun e _ => (hb e).2)

theorem distortion (hu : ∀ u, G.degree u ≤ Δ) (g : E → ℚ) (hg : ∀ e, 0 ≤ g e)
    (j : Fin 4) {α : ℚ} (ha : 0 ≤ α) (he : ∑ e, g e ≤ α*Fintype.card E) :
    (∑ x : G.Batch Δ, g (G.row Δ x j)) ≤ 2*α*Fintype.card (G.Batch Δ) := by
  have hb : (Δ : ℚ)^3*Fintype.card E ≤ Fintype.card (G.Batch Δ) := by
    exact_mod_cast (G.batch_bounds Δ hu).1
  rw [G.batch_sum]
  calc
    _ ≤ ∑ e, 2*(Δ : ℚ)^3*g e := sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast (mult_bounds (G.degree_pos e) (hu _)).2) (hg e)
    _ = 2*(Δ : ℚ)^3 * ∑ e, g e := by rw [mul_sum]
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left he
        (show 0 ≤ (Δ : ℚ)^3 by positivity),mul_le_mul_of_nonneg_left hb ha]

end SAP.Lower.Game
