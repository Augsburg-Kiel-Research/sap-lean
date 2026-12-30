/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGameNo

@[expose] public section

/-! # From game instances to SAP under the analytic estimates

All games share one padding factor. The unweighted input graph can have
parallel edges and either side may contain isolated vertices. We take
the number of edges as the degree bound.
-/

namespace SAP.Lower.Game
open Finset
noncomputable section

def Diagonal (Q : ℝ → ℝ) (d : ℝ) : Prop :=
  (q₀ : ℝ) ≤ Q t ∧ 0 ≤ d ∧ d ≤ slope ∧
    ∀ z, 0 ≤ z → z ≤ 1 → Q t + 4*(1-d)*(z-t) ≤ Q z

theorem reduction {ρ ξ α : ℚ} {s : ℕ} {β K H C η d : ℝ} {h : ℕ} {Q : ℝ → ℝ}
    (hρ : 1 ≤ ρ) (hsep : Separates ρ ξ)
    (hs : 0 < s) (ha : 0 ≤ α) (hα : 2*α+1/(s:ℚ) ≤ ξ)
    (hb : 0 ≤ β) (hK : 0 ≤ K) (hC : 0 ≤ C) (hdiag : Diagonal Q d)
    (hx : 8*η + C*(4^h * (K*√(2*β*K)) + H) ≤ 4*ξ) :
    ∃ k : ℕ, ∀ {E U V L : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype L]
      [Nonempty E] [Nonempty L] [DecidableEq U] [DecidableEq V] [DecidableEq L]
      (G : Game E U V L),
      let Δ := Fintype.card E
      let m := Fintype.card (G.Outcome Δ s)
      let n := Fintype.card (G.Outcome Δ s × Fin 4)
      let N := 7*k*n
      ∃ X : Gadget (N*N^2) (7*k*m*N^2) (2*k*n), X.D = N^2 ∧
        ∀ z y, X.scaled.Approx ρ z y →
          (G.High α → (b+f+2*ξ)*(N*N^2 : ℕ)*profitScale < X.scaled.value z) ∧
          ((∀ a, Comparison G (G.weight Δ) Q K H C η h
            ((G.list Δ s).μ a) ((G.list Δ s).R a)) →
            G.Low β → X.scaled.value z ≤ (b+f+2*ξ)*(N*N^2 : ℕ)*profitScale) := by
  obtain ⟨k,hk⟩ := Tests.all_lists hρ hsep
  refine ⟨k,?_⟩
  intro E U V L _ _ _ _ _ _ _ _ _ G Δ m n N
  have hp := G.list_pos Δ s G.degree_bound hs
  obtain ⟨X,hD,he⟩ := hk (G.list Δ s) hp
  refine ⟨X,hD,?_⟩
  intro z y hy
  obtain ⟨hl,hu⟩ := he z y hy
  constructor
  · rintro ⟨a,c,hac⟩
    exact hl (G.game_yes Δ s G.degree_bound hs a c ha hac hα)
  · intro A hlo
    obtain ⟨hq,hd,hd',ht⟩ := hdiag
    exact hu (Tests.FullNo.uniform (G.game_no Δ s G.degree_bound hs hb hK hC hlo hq hd hd' ht hx A) hp _)

end
end SAP.Lower.Game
