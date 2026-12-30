/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerPairs

@[expose] public section

/-!
The two minima over all paired overlaps and all slots of one small name.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] (Q : Data ι) (F : Finset ι)

def paired (i A j : ι) := A ∈ Q.H ∧ j ∈ F ∧ Q.X.Meet i A ∧ Q.X.Meet i j ∧ Q.Pair A j

def slacks (A : ι) := insert (Q.r A)
  ((F.filter (Q.Pair A)).image fun j => Q.r A - Q.h j)
def v (A : ι) := (Q.slacks F A).min' (insert_nonempty _ _)

def values (i : ι) := insert (Q.s i)
  (((Q.H ×ˢ F).filter fun z => Q.paired F i z.1 z.2).image fun z => Q.r z.1 - Q.h z.2)
def M (i : ι) := (Q.values F i).min' (insert_nonempty _ _)

variable {Q F} {i j k A B : ι} {G : Finset ι} {L : Line Q.X} {t : ℤ}

theorem v_le (Q : Data ι) (F : Finset ι) (A : ι) : Q.v F A ≤ Q.r A :=
  min'_le _ _ (mem_insert_self _ _)
theorem v_at (hj : j ∈ F) (hp : Q.Pair A j) : Q.v F A ≤ Q.r A - Q.h j := by
  apply min'_le
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hp⟩,rfl⟩

theorem v_witness (Q : Data ι) (F : Finset ι) (A : ι) :
    Q.v F A = Q.r A ∨ ∃ j ∈ F, Q.Pair A j ∧ Q.r A - Q.h j = Q.v F A := by
  rcases mem_insert.mp (min'_mem (Q.slacks F A) (insert_nonempty _ _)) with h|h
  · exact .inl h
  obtain ⟨j,hj,h⟩ := mem_image.mp h
  exact .inr ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,h⟩

theorem v_nonneg (hF : F ⊆ Q.floor) (hA : A ∈ Q.H) : 0 ≤ Q.v F A := by
  rcases Q.v_witness F A with e|⟨j,hj,hp,e⟩
  · exact (propsH hA).2.2.1.le.trans_eq e.symm
  exact ((ranges (propsF (hF hj)).1).2.2.1.trans (u_le hA hp.1)).trans_eq e

theorem M_le (Q : Data ι) (F : Finset ι) (i : ι) : Q.M F i ≤ Q.s i :=
  min'_le _ _ (mem_insert_self _ _)
theorem M_at (hp : Q.paired F i A j) : Q.M F i ≤ Q.r A - Q.h j := by
  apply min'_le
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨(A,j),mem_filter.mpr ⟨mem_product.mpr ⟨hp.1,hp.2.1⟩,hp⟩,rfl⟩

theorem M_witness (Q : Data ι) (F : Finset ι) (i : ι) :
    Q.M F i = Q.s i ∨ ∃ A j, Q.paired F i A j ∧ Q.r A - Q.h j = Q.M F i := by
  rcases mem_insert.mp (min'_mem (Q.values F i) (insert_nonempty _ _)) with h|h
  · exact .inl h
  obtain ⟨⟨A,j⟩,hh,he⟩ := mem_image.mp h
  exact .inr ⟨A,j,(mem_filter.mp hh).2,he⟩

theorem M_mono (Q : Data ι) (i : ι) (hg : G ⊆ F) : Q.M F i ≤ Q.M G i := by
  rcases Q.M_witness G i with e|⟨A,j,h,e⟩
  · exact (Q.M_le F i).trans_eq e.symm
  exact (M_at (F := F) (i := i) (A := A) (j := j) (Q := Q)
    ⟨h.1,hg h.2.1,h.2.2⟩).trans_eq e

theorem single_le (hi : i ∈ Q.S) : Joint.K * Q.h i ≤ Q.s i := by
  have hh := (Saturation.mem_T (mem_sdiff.mp (member hi)).1).2.2.1
  apply Rat.cast_le (K := ℝ) |>.mp
  rw [Rat.cast_mul,Joint.K,Rat.cast_pow,Rat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by decide : 1400 ≤ 1600))
    (Q.X.height_pos i).le).trans (hh.le.trans (boundsS hi).2.2)

theorem M_strict (hi : i ∈ Q.S) (hf : F ⊆ Q.floor) : Joint.K * Q.h i ≤ Q.M F i := by
  rcases Q.M_witness F i with e|⟨A,j,h,e⟩
  · exact (single_le hi).trans_eq e.symm
  obtain ⟨hA,hj,ha,hb,hp⟩ := h
  have h₁ := ha.1
  have h₂ := ha.2
  have h₃ := hb.1
  have h₄ := hb.2
  have h₅ := hp.1.1
  have h₆ := hp.1.2
  let t := max (Q.X.start i) (max (Q.X.start A) (Q.X.start j))
  have hl : Q.X.Active i t ∧ Q.X.Active j t ∧ Q.X.Active A t := by
    refine ⟨⟨le_max_left _ _,max_lt (Q.X.valid i) (max_lt h₂ h₄)⟩,
      ⟨le_max_of_le_right (le_max_right _ _),max_lt h₃ (max_lt h₆ (Q.X.valid j))⟩,
      le_max_of_le_right (le_max_left _ _),max_lt h₁ (max_lt (Q.X.valid A) h₅)⟩
  exact (Joint.strict (member hi) (propsF (hf hj)).1 hA hl.1 hl.2.1 hl.2.2).le.trans_eq e

theorem M_pos (hi : i ∈ Q.S) (hf : F ⊆ Q.floor) : 0 < Q.M F i :=
  (mul_pos (zero_lt_one.trans_le Joint.k_valid.unit) (Q.X.pos i)).trans_le (M_strict hi hf)

end Data
end
end SAP.Quantitative.Owner
