/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerEnumeration

@[expose] public section

/-! # Completeness for the explicit Unique Games list -/

namespace SAP.Lower.Game
open Finset Sampler
noncomputable section

variable {E U V L : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype L]
    [DecidableEq U] [DecidableEq L] (G : Game E U V L) (Δ s : ℕ)

abbrev Outcome := G.Batch Δ × Draw L s
abbrev Point (V L : Type) := V × (L → Bool)

def question (r : G.Outcome Δ s) (j : Fin 4) : Point V L :=
  let e := G.row Δ r.1 j
  (G.right e,fun i => decide (read r.2 j ((G.perm e).symm i) = 1))

def dictator (c : V → L) (p : Point V L) : ℚ := if p.2 (c p.1) then 1 else 0

def list := Enumeration.tests (G.question Δ s)

omit [Fintype U] [Fintype V] [Fintype L] [DecidableEq L] in
theorem dictate (c : V → L) (r : G.Outcome Δ s) (j : Fin 4) :
    dictator c (G.question Δ s r j) =
    read r.2 j ((G.perm (G.row Δ r.1 j)).symm (c (G.right (G.row Δ r.1 j)))) := by
  let l := (G.perm (G.row Δ r.1 j)).symm (c (G.right (G.row Δ r.1 j)))
  rcases binary r.2 j l with h|h <;> unfold l at h <;> simp [question,dictator,h]

omit [Fintype V] in
theorem dictator_mean (c : V → L) (j : Fin 4) :
    (∑ r, (1-dictator c (G.question Δ s r j))) = t*Fintype.card (G.Outcome Δ s) := by
  rw [Fintype.sum_prod_type]
  simp only [dictate,draw_mean,sum_const,card_univ,nsmul_eq_mul]
  unfold Outcome
  conv_rhs => rw [Fintype.card_prod,Nat.cast_mul]
  ring

omit [Fintype V] in
theorem noise_bound (hs : 0 < s) (a : U → L) (j : Fin 4) :
    (∑ r : G.Outcome Δ s, if resampled (r.2.2 j (a r.1.1)) then (1:ℚ) else 0) =
      (1/(s:ℚ))*Fintype.card (G.Outcome Δ s) := by
  rw [Fintype.sum_prod_type]
  simp only [draw_noise hs,sum_const,card_univ,nsmul_eq_mul]
  unfold Outcome
  conv_rhs => rw [Fintype.card_prod,Nat.cast_mul]
  ring

omit [Fintype V] in
theorem edge_bound (hu : ∀ u, G.degree u ≤ Δ) (a : U → L) (c : V → L)
    {α : ℚ} (ha : 0 ≤ α)
    (he : (∑ e, if G.vote a e ≠ c (G.right e) then (1:ℚ) else 0) ≤ α*Fintype.card E)
    (j : Fin 4) :
    (∑ r : G.Outcome Δ s, if G.vote a (G.row Δ r.1 j) ≠ c (G.right (G.row Δ r.1 j))
      then (1:ℚ) else 0) ≤ 2*α*Fintype.card (G.Outcome Δ s) := by
  have hh := G.distortion Δ hu
    (fun e => if G.vote a e ≠ c (G.right e) then (1:ℚ) else 0)
    (fun _ => by split <;> norm_num) j ha he
  rw [Fintype.sum_prod_type]
  rw [sum_comm]
  refine le_trans (sum_le_sum (s := (univ : Finset (Draw L s))) (fun _ _ => hh)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold Outcome
  conv_rhs => rw [Fintype.card_prod,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem game_yes (hu : ∀ u, G.degree u ≤ Δ) (hs : 0 < s)
    (a : U → L) (c : V → L) {α ξ : ℚ} (ha : 0 ≤ α)
    (he : (∑ e, if G.vote a e ≠ c (G.right e) then (1:ℚ) else 0) ≤ α*Fintype.card E)
    (hx : 2*α + 1/(s:ℚ) ≤ ξ) : (G.list Δ s).Yes ξ := by
  refine Enumeration.yes (G.question Δ s) (dictator c)
    (fun _ => by unfold dictator;split <;> simp) (G.dictator_mean Δ s c)
    (fun r => column (r.2.1 (a r.1.1)))
    (fun j r => G.vote a (G.row Δ r.1 j) ≠ c (G.right (G.row Δ r.1 j)))
    (fun j r => resampled (r.2.2 j (a r.1.1)))
    ?_ (G.edge_bound Δ s hu a c ha he) (fun j => (G.noise_bound Δ s hs a j).le) hx
  intro r j hb hn
  have hl : G.left (G.row Δ r.1 j) = r.1.1 := (r.1.2.2 j).property
  have hv := not_ne_iff.mp hb
  unfold vote at hv
  rw [G.dictate,←hv,Equiv.symm_apply_apply,hl]
  simp [Sampler.read,noisy,hn]

end
end SAP.Lower.Game
