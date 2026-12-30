/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TinyPhysical

@[expose] public section

/-! A gap has the same clock as the full input. Set profits outside it
to zero, solve in a strip of height C-2r, then discard unused labels and
translate the packing. This keeps both outer margins entirely free. -/
namespace SAP.Gap
open Finset Slit
variable {ι : Type} [DecidableEq ι] (X : Instance ι) (U : Finset ι) {r : ℚ}
    (h : 2*r < X.capacity)

def crop : Instance ι where
  toInstance := X.toInstance
  capacity := X.capacity-2*r
  cap_pos := sub_pos.mpr h
  profit i := if i ∈ U then X.profit i else 0
  profit_nonneg i := by split; exact X.profit_nonneg i; exact le_rfl

theorem same {s : Finset ι} (hs : s ⊆ U) : (crop X U h).value s = X.value s :=
  sum_congr rfl fun _ hi => ite_eq_left (hs hi)

def restore (r : ℚ) (a : Answer ι) : Answer ι :=
  ⟨a.tasks ∩ U,fun i => r+a.addr i⟩

structure Inside (X : Instance ι) (U : Finset ι) (r : ℚ) (b : Answer ι) : Prop where
  valid : X.Valid b
  sub : b.tasks ⊆ U
  range : ∀ i ∈ b.tasks, r ≤ b.addr i ∧ b.addr i + X.height i ≤ X.capacity-r

theorem value (a : Answer ι) : X.value (restore U r a).tasks = (crop X U h).value a.tasks := by
  change (a.tasks ∩ U).sum X.profit = ∑ i ∈ a.tasks, if i ∈ U then X.profit i else 0
  rw [←sum_filter,filter_mem_eq_inter]

theorem inside (hr : 0 ≤ r) {a : Answer ι} (ha : (crop X U h).Valid a) :
    Inside X U r (restore U r a) := by
  have limits (i) (hi : i ∈ (restore U r a).tasks) :
      r ≤ (restore U r a).addr i ∧ (restore U r a).addr i + X.height i ≤ X.capacity-r := by
    have hs := (mem_inter.mp hi).1
    have hl := Rat.cast_nonneg.mp (ha.bottom i hs)
    have hu : a.addr i + X.height i ≤ X.capacity-2*r := by
      have hh := ha.top i hs
      change (a.addr i:ℝ) + X.height i ≤ ((X.capacity-2*r:ℚ):ℝ) at hh
      exact_mod_cast hh
    simp only [restore]
    constructor <;> linarith
  refine ⟨⟨fun i hi => Rat.cast_nonneg.mpr (hr.trans (limits i hi).1),?_,?_⟩,
    inter_subset_right,limits⟩
  · intro i hi
    exact_mod_cast ((limits i hi).2.trans (sub_le_self _ hr))
  · intro i hi j hj ne hm
    have hs := ha.sep i (mem_inter.mp hi).1 j (mem_inter.mp hj).1 ne hm
    change (a.addr i:ℝ) + X.height i ≤ a.addr j ∨ (a.addr j:ℝ) + X.height j ≤ a.addr i at hs
    simp only [restore,Rat.cast_add]
    rcases hs with u|u
    · left; linarith
    · right; linarith

theorem translate {s : Finset ι} {y : ι → ℝ} {v d : ℚ} (hc : Central X s y r v d) :
    Central (crop X U h) s (fun i => y i-r) 0 v d := by
  have hl (i) (hi : i ∈ s) : 0 ≤ y i - (r:ℝ) := sub_nonneg.mpr (hc.inside i hi).1
  have hu (i) (hi : i ∈ s) : y i-r+(X.height i:ℝ) ≤ ((X.capacity-2*r:ℚ):ℝ) := by
    push_cast
    linarith [(hc.inside i hi).2]
  refine ⟨⟨hl,hu,?_⟩,?_,?_⟩
  · intro i hi j hj hn hm
    change y i-r+(X.height i:ℝ) ≤ y j-r ∨ y j-r+(X.height j:ℝ) ≤ y i-r
    rcases hc.fits.sep i hi j hj hn hm with e|e
    · left; linarith
    · right; linarith
  · intro i hi
    rw [Rat.cast_zero,sub_zero]
    exact ⟨hl i hi,hu i hi⟩
  · intro i hi j hj hn hm
    change y i-r+(X.height i:ℝ)+gap X d v i j ≤ y j-r ∨
      y j-r+(X.height j:ℝ)+gap X d v j i ≤ y i-r
    rcases hc.apart i hi j hj hn hm with e|e
    · left; linarith
    · right; linarith

end SAP.Gap
