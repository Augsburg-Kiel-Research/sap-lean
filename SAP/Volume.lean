/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Basic

@[expose] public section
namespace SAP
open Finset

variable {ι : Type} {X : SAP.Instance ι} {s : Finset ι} {y : ι → ℝ}
    {tasks : Finset ι} {time : ℚ} {bottom : ℝ} {w : ℚ}

/-- The bottom of the gap may be irrational. Its width and task heights
are rational. Translate to the origin and use the DSA load bound. -/
theorem slot_volume (hy : X.Fits s y) (ht : tasks ⊆ s)
    (hlive : ∀ i ∈ tasks, X.Active i time) (hw : 0 ≤ w)
    (hlo : ∀ i ∈ tasks, bottom ≤ y i) (hup : ∀ i ∈ tasks, y i+X.height i ≤ bottom+w) :
    tasks.sum X.height ≤ w := by
  have hf : (X.selected tasks).Fits (fun i => y i-bottom) w := by
    refine ⟨Rat.cast_nonneg.mpr hw,fun i => sub_nonneg.mpr (hlo i i.property),?_,?_⟩
    · intro i
      change y i-bottom+X.height i ≤ (w : ℝ)
      linarith [hup i i.property]
    · intro i j hne hm
      change y i-bottom+X.height i ≤ y j-bottom ∨ y j-bottom+X.height j ≤ y i-bottom
      rcases hy.sep i (ht i.property) j (ht j.property) (fun h => hne (Subtype.ext h)) hm with h|h
      · left; linarith
      · right; linarith
  have he := hf.sum_le time univ (fun i _ => hlive i i.property) hf.nonneg (fun i _ => hf.top i)
  have he' : (∑ i ∈ tasks, (X.height i : ℝ)) ≤ w := by
    rw [sum_subtype tasks (p := fun i => i ∈ tasks) (fun i => Iff.rfl)]
    exact he
  have hc : (↑(tasks.sum X.height) : ℝ) = ∑ i ∈ tasks, (X.height i : ℝ) := by
    classical
    clear he' he hf hup hlo hlive ht
    induction tasks using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => simp [ha, ih]
  exact Rat.cast_le.mp (hc.symm ▸ he')

end SAP
