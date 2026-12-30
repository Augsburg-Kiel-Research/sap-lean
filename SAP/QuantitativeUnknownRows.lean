/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeShadowSweep

@[expose] public section

/-!
# All weak comparisons without knowing either row

The sweep for the original instance suffices for every periodic cut
and every reflection. A second sweep on the fixed enlarged instance
simultaneously covers both exterior bands.
-/
namespace SAP.Quantitative.Rows
open Finset Cells
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι} {m : ℕ}
    (T : Schedule X m) (ok : ι → Bool) {r a : Answer ι}
    {s : Finset ι} {y : ι → ℝ} {w : ℝ}

omit [Fintype ι] in
theorem Long.menu_stack (hr : Flush X r) (K : ℕ) (ha : a ∈ Long.menu X r K) :
    ∃ b, Flush X b ∧ b.tasks ⊆ r.tasks ∧ a = stack X b := by
  rcases List.mem_append.mp ha with h | h
  · have hh (c : Bool) : Flush X (orient X r r.tasks (fun _ => c)) :=
      hr.orient (Subset.refl _) (by intros; rfl)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_,hh true,Subset.refl _,rfl⟩
    · exact ⟨_,hh false,Subset.refl _,rfl⟩
  obtain ⟨p,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
  have hs : Long.kept X r K p ⊆ r.tasks := filter_subset _ _
  exact ⟨_,hr.orient (side := fun j => c (Long.block X r K p j)) hs
    (fun _ hj _ hk hm => congrArg c (Long.same hr hj hk hm)),hs,rfl⟩

attribute [local irreducible] Path.Sweep.weak Shadow.cap

theorem menu_low (hr : Flush X r) (ho : ∀ i ∈ r.tasks, ok i = false)
    (hp : ∀ i ∈ s, ok i) (h : Load X r s) (hw : 0 ≤ w)
    (hl : w*(X.value (Path.Sweep.weak T ok).tasks:ℝ) ≤ 2+b)
    (K : ℕ) (ha : a ∈ Long.menu X r K) (he : Bands.Offered X r a s) :
    w*(X.value a.tasks:ℝ) + oneSide*(w*(X.value s:ℝ)) ≤ 2+E := by
  obtain ⟨a,haf,hs,rfl⟩ := Long.menu_stack hr K ha
  have hh := Rat.cast_le (K := ℝ) |>.mpr
    (Path.Sweep.weak_bound T ok haf hr (fun i hi => ho i (hs hi)) hp h he)
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at hh
  have hb : b ≤ E := by norm_num [b,E]
  unfold oneSide
  change w*(X.value a.tasks:ℝ) + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh hw,hl,hb]

theorem exterior_low (hr : Flush X r) (ho : ∀ i ∈ r.tasks, ok i = false)
    (hp : ∀ i ∈ s, ok i) (hy : Above X (stack X r) s y) (hw : 0 ≤ w)
    (hb : 2-3/4*E ≤ w*(X.value r.tasks:ℝ))
    (hl : w*(X.value (Shadow.cap X ok).tasks:ℝ) ≤ 2+b) :
    w*(X.value s:ℝ) ≤ 2*E/oneSide := by
  have hh := Rat.cast_le (K := ℝ) |>.mpr (Shadow.cap_bound hr ho hp hy)
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at hh
  have he : b ≤ E/4 := by norm_num [b,E]
  unfold oneSide
  linarith only [mul_le_mul_of_nonneg_left hh hw,hl,hb,he]

end SAP.Quantitative.Rows
