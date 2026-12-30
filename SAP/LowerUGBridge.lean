/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerUGGap
public import SAP.LowerUGFormulaTime

@[expose] public section

/-! # The SAP lower bound from the published binary Unique Games theorem

The interface in `LowerUGContract` matches the binary theorem, including
the parser, machine model, and graph output. The transfer below imports
Cook–Levin from CSLib Frontier. Its sole external mathematical premise
is `BinaryGapTheorem`.
-/

namespace SAP.Lower.Tape

theorem of_binary (h : BinaryGapTheorem) : UniqueGames := by
  intro α β ha hb
  have ha' : 0 < (α : ℝ) := Rat.cast_pos.mpr ha
  obtain ⟨R⟩ := h (min (α:ℝ) (1/4)) (min β (1/4))
    (lt_min ha' (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
    (lt_min hb (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨R.alphabet,lt_of_lt_of_le (by decide : 0 < 2) R.alphabetAtLeastTwo,
    UG.binary_hard.transfer (UG.game_time R) ?_⟩
  intro x
  constructor
  · intro hy
    exact ⟨_,_,_,UG.game (R.construct x),UG.nonempty _,rfl,
      UG.high _ (min_le_left _ _) (R.completeness x hy)⟩
  · intro hn
    exact ⟨_,_,_,UG.game (R.construct x),UG.nonempty _,rfl,
      UG.low _ (min_le_left _ _) (R.simpleBipartite x) (R.soundness x hn)⟩

theorem lower_bound (h : BinaryGapTheorem) {ρ : ℝ} (hρ : 1 ≤ ρ) (hu : ρ < 1107412/1100819) :
    NPHard queryCode (RealYes ρ) No :=
  hard (of_binary h) hρ hu

theorem lower_bound_168 (h : BinaryGapTheorem) : NPHard queryCode (Yes (168/167)) No :=
  hard_168 (of_binary h)

end SAP.Lower.Tape
