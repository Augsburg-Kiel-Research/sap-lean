/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.VerticalCut

@[expose] public section

/-! Side complexity from the DSA load bound. Only bodies crossed through
their centers are counted here. The other bodies contain a cut endpoint. -/
namespace SAP.Dissection
open Finset
variable {α : Type}

theorem count_stack (s : Finset α) (h y : α → ℚ) (u w : ℚ)
    (hu : 0 < u) (hw : 0 ≤ w) (height : ∀ i ∈ s, u ≤ h i)
    (bottom : ∀ i ∈ s, 0 ≤ y i) (top : ∀ i ∈ s, y i + h i ≤ w)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i + h i ≤ y j ∨ y j + h j ≤ y i) :
    (s.card : ℚ) * u ≤ w := by
  let X : DSA.Instance s :=
    ⟨fun _ => 0,fun _ => 1,fun i => h i,fun _ => zero_lt_one,
      fun i => hu.trans_le (height i i.property)⟩
  have fit : X.Fits (fun i => y i) w := by
    refine ⟨Rat.cast_nonneg.mpr hw,fun i => Rat.cast_nonneg.mpr (bottom i i.property),?_,?_⟩
    · intro i
      change (y i:ℝ) + (h i:ℝ) ≤ w
      exact_mod_cast top i i.property
    · intro i j ne _
      change (y i:ℝ) + (h i:ℝ) ≤ y j ∨ (y j:ℝ) + (h j:ℝ) ≤ y i
      exact_mod_cast sep i i.property j j.property (fun e => ne (Subtype.ext e))
  have mass := fit.sum_le 0 univ (fun _ _ => ⟨le_rfl,zero_lt_one⟩) fit.nonneg (fun i _ => fit.top i)
  have bd : (s.card : ℝ) * (u : ℝ) ≤ (w : ℝ) := by
    calc
      _ = ∑ _i : s, (u : ℝ) := by simp
      _ ≤ ∑ i : s, (X.height i:ℝ) := sum_le_sum fun i _ =>
        Rat.cast_le.mpr (height i i.property)
      _ ≤ _ := mass
  exact_mod_cast bd

namespace Bands
variable {B : Bands α} {x : ℚ} {v : Span} {iso : Finset (Segment α)} {edge : Bool}

def bottom (B : Bands α) (i : α) := B.ctr i - B.h i / 2

def Apart (B : Bands α) (i j : α) :=
  B.bottom i + B.h i ≤ B.bottom j ∨ B.bottom j + B.h j ≤ B.bottom i

theorem count (g : B.Geometry) (safe : B.avoids iso edge x v)
    (s : Finset α) (hits : ∀ i ∈ s, B.Hit iso edge x v i)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → B.Apart i j) :
    (s.card : ℚ) ≤ B.A / B.τ := by
  have ht := g.pos
  have ha : 0 < B.A := by unfold A; positivity
  by_cases ne : s.Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image s B.h ne
    have hu := g.height i (hits i hi).small
    apply le_of_mul_le_mul_right _ hu
    apply count_stack s B.h B.bottom _ _ hu (by positivity) hmin _ _ sep
    · intro j hj
      unfold bottom
      linarith [g.floor j (hits j hj).small]
    · intro j hj
      rw [div_mul_eq_mul_div,le_div_iff₀ ht]
      unfold bottom
      linarith [g.band j (hits j hj).small,comparable g safe (hits i hi) (hits j hj)]
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    positivity

end Bands
end SAP.Dissection
