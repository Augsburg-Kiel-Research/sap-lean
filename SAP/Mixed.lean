/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Slices
public import SAP.Large

@[expose] public section

/-! Composition of explicit tasks, fractional comparisons, and disjoint
available cells. Explicit labels can never earn a second profit. -/
namespace SAP.Cells
open Finset
variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {X : Instance ι} {lo w : κ → ℚ} {η : ℚ} {x : ι → κ → ℚ} {a : Answer ι}

def Free (X : Instance ι) (lo w : κ → ℚ) (a : Answer ι) (i : ι) (c : κ) : Prop :=
  i ∉ a.tasks ∧ ∀ j ∈ a.tasks, X.Meet i j →
    lo c + w c ≤ a.addr j ∨ a.addr j + X.height j ≤ lo c

def combine (a : Answer ι) (s : Finset ι) (z : ι → ℚ) : Answer ι :=
  ⟨a.tasks ∪ s,fun i => if i ∈ a.tasks then a.addr i else z i⟩

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem combine_valid {s : Finset ι} {z : ι → ℚ} (ha : X.Valid a)
    (hs : X.Fits s (fun i => (z i : ℝ)))
    (hf : ∀ i ∈ s, ∃ c, Free X lo w a i c ∧ lo c ≤ z i ∧ z i + X.height i ≤ lo c + w c) :
    X.Valid (combine a s z) ∧ X.value (combine a s z).tasks = X.value a.tasks + X.value s := by
  have ne (i : ι) (hi : i ∈ s) : i ∉ a.tasks := by
    obtain ⟨_,h,_⟩ := hf i hi
    exact h.1
  have e (i : ι) (hi : i ∈ a.tasks) : (combine a s z).addr i = a.addr i := by
    simp [combine,hi]
  have f (i : ι) (hi : i ∈ s) : (combine a s z).addr i = z i := by
    simp [combine,ne i hi]
  have diff (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ a.tasks) (hm : X.Meet i j) :
      (z i:ℝ) + X.height i ≤ a.addr j ∨ (a.addr j:ℝ) + X.height j ≤ z i := by
    obtain ⟨c,h,hb,ht⟩ := hf i hi
    rcases h.2 j hj hm with h₁ | h₂
    · left; exact_mod_cast ht.trans h₁
    · right; exact_mod_cast h₂.trans hb
  refine ⟨⟨?_,?_,?_⟩,sum_union (disjoint_left.mpr fun i hi hi' => ne i hi' hi)⟩
  · intro i hi
    rcases mem_union.mp hi with h | h
    · rw [e i h]; exact ha.bottom i h
    · rw [f i h]; exact hs.bottom i h
  · intro i hi
    rcases mem_union.mp hi with h | h
    · rw [e i h]; exact ha.top i h
    · rw [f i h]; exact hs.top i h
  · intro i hi j hj hij hm
    rcases mem_union.mp hi with u | u <;> rcases mem_union.mp hj with t | t
    · rw [e i u,e j t]; exact ha.sep i u j t hij hm
    · rw [e i u,f j t]; exact (diff j t i u (X.meet_symm hm)).symm
    · rw [f i u,e j t]; exact diff i u j t hm
    · rw [f i u,f j t]; exact hs.sep i u j t hij hm

theorem Fractional.with_explicit (A : Fractional X w η x) (hη : 0 < η) (h1 : η ≤ 1/32)
    (hlo : ∀ c, 0 ≤ lo c) (htop : ∀ c, lo c + w c ≤ X.capacity)
    (hsep : ∀ c d, c ≠ d → lo c + w c ≤ lo d ∨ lo d + w d ≤ lo c)
    (ha : X.Valid a) (hf : ∀ i c, 0 < x i c → Free X lo w a i c) :
    ∃ b : Answer ι, X.Valid b ∧ a.tasks ⊆ b.tasks ∧
      X.value a.tasks + (1-9*η)*fractionalValue X x ≤ X.value b.tasks := by
  obtain ⟨f,z,hf',_,hz,hv⟩ := A.packing hη h1 hlo htop hsep
  have hc : ∀ i ∈ assigned f, ∃ c, Free X lo w a i c ∧
      lo c ≤ z i ∧ z i + X.height i ≤ lo c + w c := by
    intro i hi
    obtain ⟨c,hc⟩ := (assigned_iff _ _).mp hi
    exact ⟨c,hf i c (hf' i c hc).1,(hf' i c hc).2⟩
  obtain ⟨h,hv'⟩ := combine_valid ha hz hc
  exact ⟨_,h,subset_union_left, hv'.symm ▸ add_le_add_right hv _⟩

end SAP.Cells
