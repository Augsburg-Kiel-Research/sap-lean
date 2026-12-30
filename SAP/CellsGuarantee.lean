/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSchedule

@[expose] public section

/-!
# Cell guarantee for a menu implementation

The input menu system has to implement the graph and its permissions.
The two contracts are local correctness of completed plays and the
ability to follow a prescribed integral comparison until a record
fails. All losses from thinning, recording, and choosing a feasible
play are proved here. The path reward incurs no multiplicative loss.
-/

namespace SAP.Cells
open Game Planner Scale Finset

variable {ι κ σ α : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq σ] {m N : ℕ} {I : Instance ι} {w : κ → ℚ} {η : ℚ} {x : ι → κ → ℚ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem fractionalValue_nonneg (A : Fractional I w η x) : 0 ≤ fractionalValue I x :=
  sum_nonneg fun i _ => sum_nonneg fun c _ => mul_nonneg (I.profit_nonneg i) (A.nonneg i c)

def Follows (T : Schedule I m) (w : κ → ℚ) (x : ι → κ → ℚ)
    (η R₀ U : ℚ) (N : ℕ) (g : Game (κ × ι) α) : Prop :=
  ∀ f : ι → Option κ, (∀ i c, f i = some c → 0 < x i c) →
    ∃ score, Replay (scale I w (tokens η N) f) univ g score ∧
      (∀ bits, R₀ + I.value (assigned f) - 2*U ≤ score bits) ∧
      (∀ bits, Trace.checked (depth η N) η (tokens η N)
          (T.trace f (scale I w (tokens η N) f) bits T.ids) →
        R₀ + I.value (assigned f) ≤ score bits)

theorem estimate (T : Schedule I m) (A : Fractional I w η x)
    (hη : 0 < η) (h1 : η ≤ 1/32) (hN : 2 ≤ N) (hm : m ≤ N)
    (hi : Fintype.card ι ≤ N) (hk : Fintype.card κ ≤ N)
    {R R₀ U : ℚ} (hu : 0 ≤ U) (hu' : U ≤ N * fractionalValue I x)
    {states : List σ} (hst : ∀ s, s ∈ states) {terminal : σ → ℚ}
    {ms : List (Stage σ (κ × ι) α)} {s : σ} {a : α} {ok : α → Prop} [DecidablePred ok]
    (valid : Valid η (tokens η N) R U ok (fun _ => 0) (fun _ => 0) (game terminal ms s a 0))
    (play : Follows T w x η R₀ U N (game terminal ms s a 0)) :
    R₀ + (1-11*η)*fractionalValue I x ≤
      returned ok R (plan η (U/(padded η N)^4) terminal states ms s a 0 (fun _ => 1)) := by
  obtain ⟨f,hf,hload,hprofit⟩ := A.thin hη h1
  obtain ⟨score,replay,fail,success⟩ := play f hf
  have he : η ≤ 1 := by linarith
  have hp := padded_ge hη he N
  have hL : (0:ℚ) ≤ tokens η N := by positivity
  have hcard : Fintype.card (κ × ι) ≤ N^2 := by
    rw [Fintype.card_prod,sq]
    exact Nat.mul_le_mul hk hi
  refine plan_guarantee (R₀ := R₀) hst valid replay hη h1 hL (hN.trans hp) (enough hη N)
    (leaves η N) (enough_tokens hη N) (fractionalValue_nonneg A) hu hu' hcard
    (scale_nonneg I w _ f A.positive hL) (test_mass I w f A.positive hL hload) ?_ ?_
  · intro bits
    linarith [fail bits]
  · intro bits good
    have hc := T.accepted f _ bits ((hm.trans hp).trans (leaves η N))
      (pays_depth hη he N) h1 hL good
    exact (add_le_add_right hprofit R₀).trans (success bits hc)

theorem estimate_epsilon {ε W R₀ v : ℚ} (hw : 0 ≤ W) (hη : η ≤ ε/32) (he : 0 ≤ ε)
    (h : R₀ + (1-11*η)*W ≤ v) : R₀ + (1-ε)*W ≤ v :=
  le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) hw) _) h

end SAP.Cells
