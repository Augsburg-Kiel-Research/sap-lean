/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerCore

@[expose] public section

/-! # The shift from blocked runs to their predecessors -/

namespace SAP.Lower.Gadget
open Finset
variable {n m P : ℕ} (G : Gadget n m P)

include G in
theorem selectors_pos : 0 < P := by
  by_contra! h
  have he := congrArg (fun x => x*G.D) (show P=0 by omega)
  simp only [zero_mul] at he
  have := G.positive
  have := G.copies
  omega

/-- Each run starts at `left k` and consists of the next D cells, with
zero-based indices. Runs are pairwise disjoint and ordered top to bottom. -/
structure Runs where
  left : Fin P → ℕ
  fits : ∀ k, left k + G.D ≤ n
  order : ∀ i j : Fin P, i.val < j.val → left i+G.D ≤ left j

namespace Runs
variable {G : Gadget n m P} (R : G.Runs)

def src (k : Fin P) : ℕ :=
  if h : k.val+1 < P then R.left ⟨k.val+1,h⟩ else n

def free (i : Fin n) : Prop := ∀ k, i.val < R.left k ∨ R.left k+G.D ≤ i.val

def omitted : Finset ℕ :=
  let v := R.left ⟨0,G.selectors_pos⟩
  Ico v (v+(G.D-1)) ∪ (univ.image fun k => R.left k+G.D-1)

def kept : Finset (Fin n) := univ.filter fun i => i.val ∉ R.omitted

def internal : Finset ℕ := univ.biUnion fun k => Ico (R.left k+1) (R.left k+G.D)

def bars : Finset (Fin (n-1)) := univ.filter fun i => label i ∉ R.internal

theorem src_after (k : Fin P) : R.left k+G.D ≤ R.src k := by
  unfold src
  split
  · exact R.order _ _ (by simp)
  · exact R.fits k

theorem kept_count : n ≤ R.kept.card+(G.D-1)+P := by
  have hc : R.omitted.card ≤ G.D-1+P := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [Nat.card_Ico]
      omega
    · exact card_image_le.trans (by simp)
  have he := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => i.val ∈ R.omitted)
  have hf : (univ.filter fun i : Fin n => i.val ∈ R.omitted).card ≤ R.omitted.card :=
    card_le_card_of_injOn Fin.val (fun _ hi => (mem_filter.mp hi).2) Fin.val_injective.injOn
  rw [card_univ,Fintype.card_fin] at he
  unfold kept
  omega

theorem bars_count : n-1 ≤ R.bars.card+P*(G.D-1) := by
  have hc : R.internal.card ≤ P*(G.D-1) := by
    refine card_biUnion_le.trans ?_
    have he := sum_le_card_nsmul univ
      (fun k => (Ico (R.left k+1) (R.left k+G.D)).card) (G.D-1)
      (by intro k _; rw [Nat.card_Ico]; omega)
    simpa using he
  have he := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n-1))))
    (fun i => label i ∈ R.internal)
  have hf : (univ.filter fun i : Fin (n-1) => label i ∈ R.internal).card ≤ R.internal.card :=
    card_le_card_of_injOn label (fun _ hi => (mem_filter.mp hi).2) label_inj.injOn
  rw [card_univ,Fintype.card_fin] at he
  unfold bars
  omega

theorem kept_origin {i : Fin n} (hi : i ∈ R.kept) :
    R.free i ∨ ∃ k, R.src k ≤ i.val ∧ i.val+1 < R.src k+G.D := by
  by_cases hf : R.free i
  · exact Or.inl hf
  unfold free at hf
  push Not at hf
  obtain ⟨k,hlo,hhi⟩ := hf
  have hm := (mem_filter.mp hi).2
  have he : i.val ≠ R.left k+G.D-1 := by
    intro he
    exact hm (mem_union_right _ (mem_image.mpr ⟨k,mem_univ _,he.symm⟩))
  have hk : 0 < k.val := by
    by_contra! hbad
    have hu : k = ⟨0,G.selectors_pos⟩ := Fin.ext (by simp;omega)
    apply hm
    refine mem_union_left _ (mem_Ico.mpr ?_)
    rw [← hu]
    omega
  let v : Fin P := ⟨k.val-1,by omega⟩
  have hv : v.val+1 = k.val := by unfold v; simp;omega
  have hs : R.src v = R.left k := by
    unfold src
    split
    · exact congrArg R.left (Fin.ext hv)
    · omega
  exact Or.inr ⟨v,by rw [hs];omega,by rw [hs];omega⟩

theorem bar_outside {i : Fin (n-1)} (hi : i ∈ R.bars) (k : Fin P) :
    label i ≤ R.left k ∨ R.left k+G.D ≤ label i := by
  have h := (mem_filter.mp hi).2
  by_contra! he
  exact h (mem_biUnion.mpr ⟨k,mem_univ _,mem_Ico.mpr ⟨he.1,he.2⟩⟩)

end Runs
end SAP.Lower.Gadget
