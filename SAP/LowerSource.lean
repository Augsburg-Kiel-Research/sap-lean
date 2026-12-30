/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerPlanEnumeration
public import SAP.LowerGVerified

@[expose] public section

/-! # The finite source promise, independently of the alphabet size -/

namespace SAP.Lower.Game

/-- All edge multiplicities are included in both promises. -/
theorem list_promises {ξ : ℚ} (hξ : 0 < ξ) (hu : ξ ≤ 1/1000000) :
    ∃ (s : ℕ) (α : ℚ) (β : ℝ), 0 < s ∧ 0 < α ∧ 0 < β ∧
      ∀ {E U V L : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype L]
        [Nonempty E] [Nonempty L] [DecidableEq U] [DecidableEq V] [DecidableEq L]
        (G : Game E U V L) (Δ : ℕ), (∀ u, G.degree u ≤ Δ) →
          (G.High α → (G.list Δ s).Yes ξ) ∧ (G.Low β → (G.list Δ s).FullNo ξ) := by
  obtain ⟨s,α,hp,ha,hα⟩ := yes_parameters hξ
  have hx : (0:ℝ) < ξ := by exact_mod_cast hξ
  have ht : (ξ:ℝ) ≤ 1/1000000 := by simpa using (Rat.cast_le (K := ℝ)).mpr hu
  obtain ⟨C,hC,hc⟩ := Gaussian.comparison.four (ξ/8) (by positivity) (by linarith)
  obtain ⟨H,h,β,hH,hh,hb,hd,he⟩ := no_parameters hx hp hC
  refine ⟨s,α,β,hp,ha,hb,?_⟩
  intro E U V L _ _ _ _ _ _ _ _ _ G Δ hΔ
  constructor
  · rintro ⟨a,c,hac⟩
    exact G.game_yes Δ s hΔ hp a c ha.le hac hα
  · intro hlo
    obtain ⟨hq,h₁,h₂,h₃⟩ := Gaussian.comparison.supporting
    exact G.game_no Δ s hΔ hp hb.le (Nat.cast_nonneg s) hC hlo hq h₁ h₂ h₃ he
      (G.comparison Δ s hp (Nat.cast_nonneg s) hH.le hh (bounded_decay hp) hd hc)

variable {e u v l : ℕ} (G : Table e u v l) (s k : ℕ)

abbrev nQuestions := Fintype.card (G.Outcome e s × Fin 4)
abbrev nTests := Fintype.card (G.Outcome e s)
abbrev padded := 7*k*G.nQuestions s
abbrev nCells := G.padded s k * (G.padded s k)^2
abbrev nRanks := 7*k*G.nTests s * (G.padded s k)^2
abbrev nBlocks := 2*k*G.nQuestions s
abbrev Task := Job (G.nCells s k) (G.nRanks s k) (G.nBlocks s k)

theorem table_degree (a : Fin u) : G.degree a ≤ e := by simpa using G.degree_bound a

variable [NeZero e] [NeZero s] [NeZero k]

theorem questions_pos : 0 < G.nQuestions s := G.list_pos e s G.table_degree (NeZero.pos _)

theorem admissible : Replication (G.padded s k) (G.nCells s k) ((G.padded s k)^2)
    (G.nBlocks s k) 100 := by
  have hp := G.questions_pos s
  have hk := NeZero.pos k
  have hh : 0 < G.padded s k := by unfold padded;positivity
  refine ⟨hh,?_,rfl,rfl,?_⟩
  · exact le_mul_of_one_le_right (by norm_num) (by exact_mod_cast hh)
  · unfold padded nBlocks p t;push_cast;ring

/-- Executable construction. Its body does not call an inverse normal,
a separation oracle, or a search through packings. -/
def build : Gadget (G.nCells s k) (G.nRanks s k) (G.nBlocks s k) :=
  ((G.plan s).pad (7*k)).make (G.admissible s k)

def storage := (G.build s k).scaled

def cutoff (ξ : ℚ) : ℚ := (b+f+2*ξ)*G.nCells s k*profitScale

theorem storage_promises {ξ : ℚ}
    (h : Replication (G.padded s k) (G.nCells s k) ((G.padded s k)^2)
      (G.nBlocks s k) ξ) :
    ((G.list e s).Yes ξ → ∃ z, (G.storage s k).Feasible z ∧
      (b+t-2*ξ)*G.nCells s k*profitScale ≤ (G.storage s k).value z) ∧
    ((G.list e s).FullNo ξ → ∀ z, (G.storage s k).Feasible z →
      (G.storage s k).value z ≤ G.cutoff s k ξ) := by
  obtain ⟨hy,hn⟩ := ((G.plan_spec s).pad (7*k)).storage h
  exact ⟨fun hyes => hy ((G.list e s).pad_yes _ hyes),fun hno =>
    hn ((G.list e s).pad_no _ (hno.uniform (G.questions_pos s) _))⟩

end SAP.Lower.Game
