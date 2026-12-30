/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepScene

@[expose] public section

/-! Rational consistency checks for explicit placements. One reflection handles the two orientations. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny


namespace Scene
open Cells

structure Feasible {ι : Type} (L : Scene ι) (X : Instance ι) (R : ℚ) : Prop where
  tall : ∀ A ∈ L.H, 0 ≤ L.main A ∧ L.main A ≤ r X A ∧ r X A ≤ R
  time : ∀ A ∈ L.H, ∀ B ∈ L.H, A ≠ B → ¬X.Meet A B
  neighbors : ∀ j ∈ L.F, j ∉ L.H ∧ L.Meets X j
  body : ∀ j ∈ L.F, 0 ≤ L.bottom j ∧ L.bottom j + X.height j ≤ R ∧
    L.bottom j + X.height j ≤ L.edge j
  stack : ∀ j ∈ L.F, ∀ k ∈ L.F, j ≠ k → X.Meet j k →
    L.bottom j + X.height j ≤ L.bottom k ∨ L.bottom k + X.height k ≤ L.bottom j
  split : ∀ j ∈ L.F, ∀ A ∈ L.H, X.Meet j A → L.bottom j + X.height j ≤ L.main A

variable {ι : Type} [DecidableEq ι] (L : Scene ι) (X : Instance ι)

def base (i : ι) := if i ∈ L.H then L.main i else L.bottom i
def address (i : ι) := if L.a then r X i - L.base i else L.base i
def labels : Answer ι := ⟨L.H ∪ L.F,L.address X⟩

variable {L X} {R : ℚ} {i j : ι}

theorem Feasible.base_lower (h : L.Feasible X R) (hi : i ∈ L.H ∪ L.F) : 0 ≤ L.base i := by
  unfold base
  split
  · exact (h.tall _ ‹_›).1
  · exact (h.body i ((mem_union.mp hi).resolve_left ‹_›)).1

theorem Feasible.base_upper (h : L.Feasible X R) (hr : 2*R ≤ X.capacity)
    (hi : i ∈ L.H ∪ L.F) : L.base i + X.height i ≤ X.capacity := by
  unfold base
  split
  · exact le_sub_iff_add_le.mp (h.tall _ ‹_›).2.1
  · have hh := (h.body i ((mem_union.mp hi).resolve_left ‹_›)).2.1
    linarith only [hh,hr,X.cap_pos]

theorem Feasible.base_sep (h : L.Feasible X R) (hi : i ∈ L.H ∪ L.F)
    (hj : j ∈ L.H ∪ L.F) (he : i ≠ j) (hm : X.Meet i j) :
    L.base i + X.height i ≤ L.base j ∨ L.base j + X.height j ≤ L.base i := by
  unfold base
  split_ifs with h₁ h₂ h₂
  · exact False.elim (h.time _ h₁ _ h₂ he hm)
  · exact .inr (h.split _ ((mem_union.mp hj).resolve_left h₂) _ h₁ (X.meet_symm hm))
  · exact .inl (h.split _ ((mem_union.mp hi).resolve_left h₁) _ h₂ hm)
  exact h.stack _ ((mem_union.mp hi).resolve_left h₁) _ ((mem_union.mp hj).resolve_left h₂) he hm

theorem Feasible.valid (h : L.Feasible X R) (hr : 2*R ≤ X.capacity) :
    X.Valid (L.labels X) := by
  have b (i : ι) (hi : i ∈ L.H ∪ L.F) : 0 ≤ L.address X i ∧
      L.address X i + X.height i ≤ X.capacity := by
    have hu := h.base_upper hr hi
    have hl := h.base_lower hi
    unfold address r
    split <;> constructor <;> linarith only [hu,hl]
  refine ⟨fun i hi => by exact_mod_cast (b i hi).1,fun i hi => by exact_mod_cast (b i hi).2,?_⟩
  intro i hi j hj he hm
  have he' : L.address X i + X.height i ≤ L.address X j ∨
      L.address X j + X.height j ≤ L.address X i := by
    unfold address r
    split
    · rcases h.base_sep hi hj he hm with h₀|h₀
      · right; linarith only [h₀]
      · left; linarith only [h₀]
    exact h.base_sep hi hj he hm
  exact_mod_cast he'

theorem Feasible.value (h : L.Feasible X R) :
    X.value (L.labels X).tasks = X.value L.H + X.value L.F :=
  sum_union (disjoint_left.mpr fun _ hi hj => (h.neighbors _ hj).1 hi)

end Scene
end SAP.Quantitative.Saturation
