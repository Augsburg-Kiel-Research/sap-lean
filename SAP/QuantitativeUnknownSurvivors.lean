/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeUnknownStrong

@[expose] public section

/-!
# All three survivor scores for a single unknown-row menu

The actual candidates depend only on the schedule and permissions.
The alternating cut, the choice of a leaf orientation and all seven
block shifts are used exclusively for the proof of the lower bound.
-/
namespace SAP.Quantitative.Rows.Survivors
open Finset Cells
attribute [local irreducible] Tile.cut Path.Sweep.weak
variable {ι : Type} [LinearOrder ι] [Fintype ι]
    {X : Instance ι} {rows : Answer ι} {all s : Finset ι}
    {q : Mass} {scale : ℝ} {y : ι → ℝ} {m : ℕ} (T : Schedule X m)
    (h : Survivors X rows all s q scale y) (ok : ι → Bool)
    (ho : ∀ i ∈ rows.tasks, ok i = false) (hp : ∀ i ∈ s, ok i)
    (load : Load X rows s)

theorem cut_score (j : ℕ) :
    h.data.blockScore j ≤ scale*(X.value (Tile.cut X all (2^27)).tasks:ℝ) := by
  have he := Tile.cut_spine h.flush h.disjoint h.subset h.fits h.sep
    (by positivity : 0 < (2:ℕ)^27) h.short j
  rw [Leaves.blockScore,h.realizes.scaling]
  change scale*(X.value rows.tasks:ℝ) - scale*(X.value (leaves X rows):ℝ) +
    scale * assigned s (fun i => (X.profit i:ℝ)) (markCount X all rows) j / 4 ≤ _
  rw [← mul_sub,mul_div_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left he h.nonneg

include h ho hp load
theorem leaf_score :
    h.data.leafScore ≤ scale*(X.value (Path.Sweep.weak T ok).tasks:ℝ) := by
  obtain ⟨c,_,hb,hclear⟩ := h.flush.leaf_comparison
  have offer : Bands.Offered X rows (withLeaves X rows c) s :=
    ⟨(h.disjoint.mono_right h.subset).mono_left (retain_sub X rows c),
      fun i _ => hclear i _ (width_slack X rows i)⟩
  have ha := h.flush.orient (side := fun _ => c) (retain_sub X rows c) (by intros; rfl)
  have hs := Path.Sweep.strong_score T ok ha h.flush
    (fun i hi => ho i (retain_sub X rows c hi)) hp load offer h.spread h.nonneg
  have hl : (X.value rows.tasks:ℝ) + (X.value (leaves X rows):ℝ) ≤
      2*(X.value (withLeaves X rows c).tasks:ℝ) := by exact_mod_cast hb
  change (scale*(X.value rows.tasks:ℝ) + scale*(X.value (leaves X rows):ℝ))/2 +
    (1-1/2^9)*(∑ i ∈ s, scale*(X.profit i:ℝ)) ≤ _
  rw [profit_sum]
  have hm := mul_le_mul_of_nonneg_left hl h.nonneg
  unfold withLeaves at hm
  linarith only [hm,hs]

theorem shift_score :
    h.data.shiftScore ≤ scale*(X.value (Path.Sweep.weak T ok).tasks:ℝ) := by
  obtain ⟨p,_,hs⟩ := Phase.shift_score (t := h.data) scale h.flush rfl h.upper
    h.opposite (fun _ _ => rfl) h.short
  let a := Phase.trial X rows (2^27) p
  let u := Phase.clearSet X rows s (2^27) p
  have hu : u ⊆ s := filter_subset _ _
  have offer : Bands.Offered X rows a u :=
    ⟨(h.disjoint.mono_right (hu.trans h.subset)).mono_left (filter_subset _ _),
      fun _ hi => (mem_filter.mp hi).2⟩
  have he : Phase.keep X rows (2^27) p ⊆ rows.tasks := filter_subset _ _
  have ha := h.flush.orient (side := Phase.orientation X rows (2^27) p) he
    (fun _ hi _ hj => Phase.agree h.flush (by positivity) hi hj)
  have hl := Path.Sweep.strong_score T ok ha h.flush (fun i hi => ho i (he hi))
    (fun i hi => hp _ (hu hi)) (load.restrict hu) offer (h.spread.restrict hu) h.nonneg
  apply hs.trans
  change scale*(X.value a.tasks:ℝ) + (99/100)*(∑ i ∈ u, scale*(X.profit i:ℝ)) ≤ _
  rw [profit_sum]
  have hn := mul_nonneg h.nonneg (Rat.cast_nonneg (K := ℝ) |>.mpr (X.value_nonneg u))
  exact le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (99:ℝ)/100 ≤ 1-1/2^9) hn) _) hl


theorem unknown_gain (hn : q.Near) (hh : q.H ≤ 1/2^32) :
    2+b < scale*(X.value (Path.Sweep.weak T ok).tasks:ℝ) ∨
    2+b < scale*(X.value (Tile.cut X all (2^27)).tasks:ℝ) := by
  rcases h.data.gain hn hh with hg|hg|⟨j,_,hg⟩
  · exact Or.inl (hg.trans_le (h.shift_score T ok ho hp load))
  · exact Or.inl (hg.trans_le (h.leaf_score T ok ho hp load))
  · exact Or.inr (hg.trans_le (h.cut_score j))

end SAP.Quantitative.Rows.Survivors
