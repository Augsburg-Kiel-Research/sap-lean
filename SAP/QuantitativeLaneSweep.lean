/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeLanes

@[expose] public section

/-!
# Optimizing the chosen lanes with the explicit DSA sweep
-/
namespace SAP.Quantitative.Rows.Bands
open Finset Cells

variable {ι : Type} [LinearOrder ι]
  {X : Instance ι} {m : ℕ} (T : Schedule X m)

def positions (X : Instance ι) (N : ℕ) (n : ℤ) :=
  (List.finRange N).map (position X N n)

def laneOK (X : Instance ι) (rows a : Answer ι) (N : ℕ) (n : ℤ) (i : ι) (_ : ℚ) :=
  decide (Eligible X rows a n i ∧ InClass X n N i)

def sweep (rows a : Answer ι) (N : ℕ) (n : ℤ) :=
  Explicit.run X (positions X N n) (laneOK X rows a N n) T.ids

theorem sweep_valid (rows a : Answer ι) (N : ℕ) (n : ℤ) :
    X.Valid (sweep T rows a N n) ∧
    ∀ i ∈ (sweep T rows a N n).tasks, Eligible X rows a n i ∧
      lo X n ≤ (sweep T rows a N n).addr i ∧
      (sweep T rows a N n).addr i + X.height i ≤ lo X n + size n := by
  obtain ⟨hv,he⟩ := Explicit.run_allowed X (positions X N n) (laneOK X rows a N n) T.ids
  refine ⟨hv,?_⟩
  intro i hi
  obtain ⟨_,hg,hc⟩ := he i hi
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true hc
  obtain ⟨c,_,hy⟩ := List.mem_map.mp hg
  rw [sweep,← hy]
  exact ⟨h₁,position_range X N n c h₂⟩

variable [Fintype ι] {rows a : Answer ι} {s : Finset ι} {N : ℕ} {n : ℤ}

theorem lane_placement (h : Load X rows s) (hg : ∀ i ∈ s, bucket X rows i = n)
    (hc : ∀ i ∈ s, InClass X n N i) (ho : Offered X rows a s)
    (hn : n ∈ levels X rows) (f : ι → Fin N)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X.Meet i j → f i ≠ f j) :
    Explicit.Allowed X (positions X N n) (laneOK X rows a N n) T.ids
      ⟨s,fun i => position X N n (f i)⟩ := by
  constructor
  · constructor
    · intro i hi
      exact Rat.cast_nonneg.mpr ((floor X rows hn).trans (position_range X N n _ (hc i hi)).1)
    · intro i hi
      rw [← Rat.cast_add,Rat.cast_le]
      exact (position_range X N n _ (hc i hi)).2.trans (ceiling X n)
    · intro i hi j hj ne hm
      rw [← Rat.cast_add,← Rat.cast_add,Rat.cast_le,Rat.cast_le]
      rcases lt_or_gt_of_ne (hf i hi j hj ne hm) with h' | h'
      · exact Or.inl (position_sep X N n h' (hc i hi))
      · exact Or.inr (position_sep X N n h' (hc j hj))
  · intro i hi
    refine ⟨T.all i,List.mem_map.mpr ⟨f i,List.mem_finRange _,rfl⟩,decide_eq_true ?_⟩
    refine ⟨⟨hg i hi,disjoint_right.mp ho.1 hi,?_⟩,hc i hi⟩
    intro j hj hm
    rw [lo,← hg i hi]
    exact (ho.2 i hi j hj hm).trans (sub_le_sub_left (Tiny.bracket (h.pos hi)).1 _)

theorem lane_bound (hN : 0 < N) (hn : n ∈ levels X rows)
    (h : Load X rows s) (hg : ∀ i ∈ s, bucket X rows i = n)
    (hc : ∀ i ∈ s, InClass X n N i) (ho : Offered X rows a s) :
    X.value s ≤ 16*X.value (sweep T rows a N n).tasks := by
  obtain ⟨u,hu,hv,f,hf⟩ := lanes hN (active_bound h hg hc)
  have he := lane_placement T (h.restrict hu) (fun i hi => hg i (hu hi))
    (fun i hi => hc i (hu hi)) (ho.restrict hu) hn f hf
  exact hv.trans (mul_le_mul_of_nonneg_left (Explicit.run_max _ _ _ T.nodup he) (by norm_num))

end SAP.Quantitative.Rows.Bands
