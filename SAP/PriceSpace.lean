/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceRound

@[expose] public section

/-! Simultaneous clearance at every mark, with the same division for the
entire lifetime of a task on either edge. -/
namespace SAP.Quantitative.Price
open Finset
open Position Position.Layer
open Tiny (clearance inward)
noncomputable section

variable {ι : Type} {P : Classes ι} {V : Plan} {y : ι → ℝ} {a d : Bool}
    {r : ℕ} {j : ι} {k : ℤ} {c : Choice}

theorem Shift.space (h : Shift P V y a j k c) (hy : P.X.Fits P.s y)
    (hj : j ∈ P.H) (hc : Chosen P V y a r j k) (d : Bool) :
    margin*V.scale k ≤ side P.X (j,c) d := by
  have hp := V.positive k
  have hs := Rat.cast_le (K := ℝ) |>.mpr (mul_le_mul_of_nonneg_right msmall hp.le)
  push_cast at hs
  have hm := mul_pos mpos (Rat.cast_pos (K := ℝ) |>.mpr hp)
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_mul]
  rcases Bool.eq_or_eq_not d a with e|e
  · rw [e]; linarith only [h.low,hc.low,hs,hm]
  · rw [e]; linarith only [h.other,clearance_nonneg hy hj (!a),hm]

theorem Shift.free (h : Shift P V y a j k c) (hy : P.X.Fits P.s y)
    (hj : j ∈ P.H) (hc : Chosen P V y a r j k) {x : ℝ} (hx : x ≤ clearance P.X y d j) :
    image a d (V.scale k) x + margin*V.scale k ≤ (side P.X (j,c) d:ℝ) := by
  have hp := Rat.cast_pos (K := ℝ) |>.mpr (V.positive k)
  have he := (increasing a d (V.scale k)).monotone hx
  have hm := mul_pos mpos hp
  have hu := Rat.cast_le (K := ℝ) |>.mpr hc.cap
  rw [Rat.cast_mul] at hu
  have ht := (clearance_le hy hj d).trans hu
  by_cases hd : d = a
  · subst d
    linarith only [he,h.low,test_top a hp.le hc.low ht]
  · have ho := other_top hd ht
    have e : d = !a := by cases a <;> cases d <;> first | rfl | contradiction
    rw [e] at ho he ⊢
    linarith only [he,h.other,ho,hm]

theorem divides [DecidableEq ι] {D : ι → Bool} {U : Finset ι} (hy : P.X.Fits P.s y)
    (hu : U ⊆ (graph P y D V.δ).left a) (r : ℕ) :
    ∃ z : ι → Choice, ∀ j ∈ marks P V y a U r, Shift P V y a j (picked P V y a r j) (z j) := by
  have h (j : ι) : ∃ c, j ∈ marks P V y a U r → Shift P V y a j (picked P V y a r j) c := by
    by_cases hj : j ∈ marks P V y a U r
    · obtain ⟨hl,hc⟩ := marked hy hu hj
      obtain ⟨c,hc⟩ := shifted hy hl hc
      exact ⟨c,fun _ => hc⟩
    exact ⟨Position.initial grid.n,fun h => (hj h).elim⟩
  exact Classical.axiomOfChoice h

end
end SAP.Quantitative.Price
