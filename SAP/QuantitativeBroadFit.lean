/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadPotential

@[expose] public section

/-!
# Testing one placement in a reserved interval

It is enough to test the left endpoint and the tops of the
already placed bodies. If no test succeeds, the entire interval
is covered by threefold expansions of the earlier, taller bodies.
-/
namespace SAP.Quantitative.Trim.Broad
open Finset
variable {ι : Type} [LinearOrder ι] (X : Instance ι) (L R : ι → ℚ) (a : Answer ι)

def clear (i : ι) (z : ℚ) :=
  L i ≤ z ∧ z + X.height i ≤ R i ∧
  ∀ j ∈ a.tasks, a.addr j + X.height j ≤ z ∨ z + X.height i ≤ a.addr j

instance (i : ι) (z : ℚ) : Decidable (clear X L R a i z) := by unfold clear; infer_instance

def candidates (i : ι) := insert (L i) (a.tasks.image (fun j => a.addr j + X.height j))
def choices (i : ι) := (candidates X L a i).filter (clear X L R a i)

def place (i : ι) (z : ℚ) : Answer ι :=
  ⟨insert i a.tasks,fun j => if j = i then z else a.addr j⟩

def expandL (i : ι) := a.addr i - X.height i
def expandR (i : ι) := a.addr i + 2*X.height i

structure Packed : Prop where
  range : ∀ i ∈ a.tasks, L i ≤ a.addr i ∧ a.addr i + X.height i ≤ R i
  apart : ∀ i ∈ a.tasks, ∀ j ∈ a.tasks, i ≠ j →
    a.addr i + X.height i ≤ a.addr j ∨ a.addr j + X.height j ≤ a.addr i

def Covered (i : ι) := ∀ z, L i ≤ z → z < R i →
  ∃ j ∈ a.tasks, expandL X a j ≤ z ∧ z < expandR X a j

variable {X L R a} {i : ι} {z : ℚ}

omit [LinearOrder ι] in
theorem can_place (h : clear X L R a i z) : (choices X L R a i).Nonempty := by
  let v := (candidates X L a i).filter (· ≤ z)
  have hh : L i ∈ v := mem_filter.mpr ⟨mem_insert_self _ _,h.1⟩
  let u := v.max' ⟨_,hh⟩
  have he := mem_filter.mp (v.max'_mem ⟨_,hh⟩)
  refine ⟨u,mem_filter.mpr ⟨he.1,le_max' _ _ hh,
    (add_le_add_left he.2 _).trans h.2.1,?_⟩⟩
  intro j hj
  rcases h.2.2 _ hj with h₁|h₁
  · exact Or.inl (le_max' v (a.addr j + X.height j) (mem_filter.mpr ⟨mem_insert_of_mem
      (mem_image_of_mem _ hj),h₁⟩))
  · exact Or.inr ((add_le_add_left he.2 _).trans h₁)

theorem Packed.place (h : Packed X L R a)
    (hc : clear X L R a i z) :
    Packed X L R (Broad.place a i z) := by
  constructor
  · intro j hj
    by_cases he : j = i
    · subst j
      simpa [Broad.place] using And.intro hc.1 hc.2.1
    · simpa [Broad.place,he] using h.range _ ((mem_insert.mp hj).resolve_left he)
  · intro j hj k hk ne
    by_cases he : j = i
    · subst j
      simpa [Broad.place,ne.symm] using
        (hc.2.2 k ((mem_insert.mp hk).resolve_left ne.symm)).symm
    by_cases hf : k = i
    · subst k
      simpa [Broad.place,he] using hc.2.2 j ((mem_insert.mp hj).resolve_left he)
    simpa [Broad.place,he,hf] using
      h.apart _ ((mem_insert.mp hj).resolve_left he) _ ((mem_insert.mp hk).resolve_left hf) ne

omit [LinearOrder ι] in
theorem failed (h : ¬ (choices X L R a i).Nonempty) (fit : L i + X.height i ≤ R i)
    (tall : ∀ j ∈ a.tasks, X.height i ≤ X.height j) : Covered X L R a i := by
  intro y hl hr
  by_contra hn
  let z := max (L i) (y - X.height i)
  have hz : z + X.height i ≤ R i := by
    unfold z
    rw [← le_sub_iff_add_le,max_le_iff]
    exact ⟨by linarith only [fit],sub_le_sub_right hr.le _⟩
  apply h
  apply can_place (z := z)
  refine ⟨le_max_left _ _,hz,?_⟩
  intro j hj
  by_cases he : a.addr j + X.height j ≤ z
  · exact Or.inl he
  by_cases hf : z + X.height i ≤ a.addr j
  · exact Or.inr hf
  have hu : z ≤ y := max_le hl (sub_le_self _ (X.pos _).le)
  have hm : y - X.height i ≤ z := le_max_right _ _
  apply False.elim
  exact hn ⟨j,hj,by unfold expandL; linarith only [hu,hf,tall _ hj],
    by unfold expandR; linarith only [he,hm,tall _ hj]⟩

end SAP.Quantitative.Trim.Broad
