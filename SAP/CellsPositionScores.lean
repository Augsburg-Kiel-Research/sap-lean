/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionTests

@[expose] public section

/-! The two position comparisons use one list of 8012 trial plans.
The comparison subset, side and residue are chosen only in the proof. -/
namespace SAP.Quantitative.Cutoff
open Finset Position

variable {ι κ : Type}

theorem visible_average [Fintype κ] [Nonempty κ] (P : Classes ι)
    (y : ι → ℝ) (D : ι → Bool) (A : κ → Plan) (U : Finset ι)
    (hv : ∀ i ∈ U, ∃ t, Visible (A t) P y D i) :
    ∃ t, ∃ W : Finset ι, (∀ i ∈ W, Visible (A t) P y D i) ∧
      P.X.value U ≤ Fintype.card κ * P.X.value W := by
  classical
  let W (t : κ) := U.filter fun i => Visible (A t) P y D i
  have he : P.X.value U ≤ ∑ t, P.X.value (W t) := by
    simp only [W,Instance.value,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    obtain ⟨t,ht⟩ := hv i hi
    apply le_trans _ (single_le_sum (f := fun t => if Visible (A t) P y D i then P.X.profit i else 0)
      (by intro j _; split; exact P.X.profit_nonneg _; exact le_rfl) (mem_univ t))
    simp [ht]
  have h : (∑ _t : κ, P.X.value U) ≤ ∑ t, Fintype.card κ * P.X.value (W t) := by
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨t,W t,fun _ hi => (mem_filter.mp hi).2,ht⟩

variable [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (s : Finset ι) (h : Retained X k s) {y : ι → ℝ} (hy : X.Fits s y)
    {D : ι → Bool} (hs : Sides (classes X k s) y D)

def tests := positionOutputs X k ids hn all (plans X ids)

theorem tests_length : (tests X k ids hn all).length = 8012*n := by
  rw [tests,position_length,plans_length]

theorem tests_valid (a : Answer ι) (ha : a ∈ tests X k ids hn all) : X.Valid a :=
  position_valid X k ids hn all (plans X ids) a ha

include h hy hs in
theorem test_score [Fintype κ] [Nonempty κ] (hp : 0 < X.value s)
    (A : κ → Plan) (ha : ∀ t, A t ∈ plans X ids) (U : Finset ι)
    (hv : ∀ i ∈ U, ∃ t, Visible (A t) (classes X k s) y D i) :
    Covers X s (tests X k ids hn all)
      (((classes X k s).mass hp).B + share X s U / Fintype.card κ) := by
  obtain ⟨t,W,hw,hl⟩ := visible_average (classes X k s) y D A U hv
  obtain ⟨b,hb,hv⟩ := position_score X k ids hn all _ s h hy hs (ha t) hw hp
  have ht := Rat.cast_pos (K := ℝ) |>.mpr hp
  have h₁ : (X.value U:ℝ) ≤ Fintype.card κ * (X.value W:ℝ) := by exact_mod_cast hl
  have h₂ : share X s U / Fintype.card κ ≤ share X s W := by
    rw [share,share,div_right_comm,div_le_div_iff_of_pos_right ht,
      div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := κ) : (0:ℝ) < Fintype.card κ)]
    linarith only [h₁]
  exact ⟨b,hb,(mul_le_mul_of_nonneg_right
    (sub_le_sub (add_le_add_right h₂ _) le_rfl) ht.le).trans hv⟩

include h hy hs in
theorem away_score (hp : 0 < X.value s) :
    let P := classes X k s
    Covers X s (tests X k ids hn all)
      ((P.mass hp).B + share X s (awayNames P y D) / (2*4004)) := by
  let Q := classes X k s
  have hv := away_visible (P := Q) ids all hy hs
  have ht := test_score (κ := Bool × Fin 4004) X k ids hn all s h hy hs hp
    (fun t => awayPlan Q.X ids t.1 t.2)
    (fun t => away_mem X ids t.1 t.2) (awayNames Q y D) hv
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat] using ht

include h hy hs in
theorem extra_score (hp : 0 < X.value s) (edge : Bool) :
    let P := classes X k s
    Covers X s (tests X k ids hn all)
      ((P.mass hp).B + share X s (extraNames P y D edge) / 2) := by
  have ht := test_score X k ids hn all s h hy hs hp
    (extraPlan X ids edge) (extra_mem X ids edge) _ (extra_visible ids all hy hs edge)
  simpa only [Fintype.card_bool,Nat.cast_ofNat] using ht

include h hy hs in
theorem position_bounds (hp : 0 < X.value s) (hnr : ((classes X k s).mass hp).Near)
    (low : ∀ t, Covers X s (tests X k ids hn all) t → t ≤ 2+b) :
    let P := classes X k s
    share X s (awayNames P y D) ≤ 6*4004*b ∧
      ∀ edge, share X s (extraNames P y D edge) ≤ 6*b := by
  constructor
  · have hv := low _ (away_score X k ids hn all s h hy hs hp)
    linarith only [hv,hnr.b_low]
  · intro edge
    have hv := low _ (extra_score X k ids hn all s h hy hs hp edge)
    linarith only [hv,hnr.b_low]

end SAP.Quantitative.Cutoff
