/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CutTable

@[expose] public section

/-! Charges are indexed by payer. A surviving task may need to protect
a fragment of a task that was itself discarded. Coincident charges from
the same task can be collapsed, since one lost segment suffices. -/
namespace SAP.Dissection.Payments
open Finset
variable {α β : Type} [DecidableEq β] (s : Finset α) (w : α → ℚ) (pay : α → Finset β)

def segments := s.biUnion pay
def cost (e : β) := ∑ i ∈ s, if e ∈ pay i then w i else 0
def keep (isolated : Finset β) := s.filter fun i => pay i ⊆ isolated

theorem charges (t : Finset β) :
    t.sum (cost s w pay) = ∑ i ∈ s, ((t ∩ pay i).card : ℚ) * w i := by
  unfold cost
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter]

theorem budget (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, (pay i).card ≤ 4) :
    (segments s pay).sum (cost s w pay) ≤ 4 * s.sum w := by
  rw [charges, mul_sum]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (hw i hi)
  exact_mod_cast (card_le_card inter_subset_right).trans (hp i hi)

variable (isolated : Finset β)

theorem loss (hw : ∀ i ∈ s, 0 ≤ w i) :
    s.sum w - (keep s pay isolated).sum w ≤
      (segments s pay \ isolated).sum (cost s w pay) := by
  rw [charges,keep,sum_filter,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  split
  · rw [sub_self]
    exact mul_nonneg (by positivity) (hw i hi)
  · rename_i h
    obtain ⟨e,he,hne⟩ := not_subset.mp h
    have hh : ((segments s pay \ isolated) ∩ pay i).Nonempty :=
      ⟨e,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,he⟩,hne⟩,he⟩⟩
    rw [sub_zero]
    exact le_mul_of_one_le_left (hw i hi) (by exact_mod_cast card_pos.mpr hh)

theorem profit {γ : ℚ} (hγ : 0 ≤ γ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hp : ∀ i ∈ s, (pay i).card ≤ 4)
    (hd : (segments s pay \ isolated).sum (cost s w pay) ≤
      γ / 4 * (segments s pay).sum (cost s w pay)) :
    (1-γ) * s.sum w ≤ (keep s pay isolated).sum w := by
  have h := (loss s w pay isolated hw).trans <| hd.trans <|
    mul_le_mul_of_nonneg_left (budget s w pay hw hp) (by positivity)
  linarith

end SAP.Dissection.Payments
