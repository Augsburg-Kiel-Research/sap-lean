/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerDecay

@[expose] public section

/-! # The game-to-storage reduction under the analytic estimates

The high- and low-value hypotheses below count edges of the original
unweighted graph. The parameters are chosen before the alphabet and graph.
No computational hardness assumption is needed for this implication.
-/

namespace SAP.Lower.Game
noncomputable section

def Gap (ρ : ℚ) : Prop :=
  ∃ (α : ℚ) (β : ℝ) (s k : ℕ) (ξ : ℚ),
    0 < α ∧ 0 < β ∧ 0 < s ∧ Separates ρ ξ ∧
    ∀ {E U V L : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype L]
      [Nonempty E] [Nonempty L] [DecidableEq U] [DecidableEq V] [DecidableEq L]
      (G : Game E U V L),
      let Δ := Fintype.card E
      let m := Fintype.card (G.Outcome Δ s)
      let n := Fintype.card (G.Outcome Δ s × Fin 4)
      let N := 7*k*n
      ∃ X : Gadget (N*N^2) (7*k*m*N^2) (2*k*n), X.D = N^2 ∧
        ∀ z y, X.scaled.Approx ρ z y →
          (G.High α → (b+f+2*ξ)*(N*N^2 : ℕ)*profitScale < X.scaled.value z) ∧
          (G.Low β → X.scaled.value z ≤ (b+f+2*ξ)*(N*N^2 : ℕ)*profitScale)

theorem game_gap {ρ ξ : ℚ} (hρ : 1 ≤ ρ) (hs : Separates ρ ξ)
    {Q : ℝ → ℝ} {d : ℝ} (hd : Diagonal Q d)
    (hc : ∀ η : ℝ, 0 < η → η < 1/2 → ∃ C, 0 ≤ C ∧ FourCompare Q C η) :
    Gap ρ := by
  obtain ⟨s,α,hp,ha,hα⟩ := yes_parameters hs.1
  have hx : (0:ℝ) < ξ := by exact_mod_cast hs.1
  have hu : (ξ:ℝ) ≤ 1/1000000 := by simpa using (Rat.cast_le (K := ℝ)).mpr hs.2.1
  obtain ⟨C,hC,hc'⟩ := hc (ξ/8) (by positivity) (by linarith)
  obtain ⟨H,h,β,hH,hh,hb,ht,he⟩ := no_parameters hx hp hC
  obtain ⟨k,hk⟩ := reduction hρ hs hp ha.le hα hb.le (Nat.cast_nonneg s) hC hd he
  refine ⟨α,β,s,k,ξ,ha,hb,hp,hs,?_⟩
  intro E U V L _ _ _ _ _ _ _ _ _ G Δ m n N
  obtain ⟨X,hD,hX⟩ := hk G
  refine ⟨X,hD,?_⟩
  intro z y hy
  obtain ⟨hl,hr⟩ := hX z y hy
  exact ⟨hl,hr (G.comparison Δ s hp (Nat.cast_nonneg s) hH.le hh (bounded_decay hp) ht hc')⟩

theorem game_gap_below {ρ : ℚ} (hρ : 1 ≤ ρ) (hr : ρ < 1107412/1100819)
    {Q : ℝ → ℝ} {d : ℝ} (hd : Diagonal Q d)
    (hc : ∀ η : ℝ, 0 < η → η < 1/2 → ∃ C, 0 ≤ C ∧ FourCompare Q C η) :
    Gap ρ := by
  obtain ⟨ξ,hs⟩ := separates_below hρ hr
  exact game_gap hρ hs hd hc

theorem game_gap_168 {Q : ℝ → ℝ} {d : ℝ} (hd : Diagonal Q d)
    (hc : ∀ η : ℝ, 0 < η → η < 1/2 → ∃ C, 0 ≤ C ∧ FourCompare Q C η) :
    Gap (168/167) :=
  game_gap (by norm_num) separates_168 hd hc

end
end SAP.Lower.Game
