/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerTrace

@[expose] public section

/-!
The two obstructions enter the request's lifetime from opposite ends. All arguments use the same closed interval model in the reversed time order.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}
variable {w : ℚ}

theorem floor_end (L : Line Q.X) (hj : j ∈ F) (hf : F ⊆ Q.floor)
    (hm : Q.X.Meet i j) (hu : Q.u j < w) (hw : w ≤ Q.M F i) :
    Q.floorTrace F L (L.l i) w j ∨ Q.floorTrace F L.rev (L.rev.l i) w j := by
  obtain ⟨A,hA,hp,he⟩ := u_witness (propsF (hf hj)).1
  obtain ⟨t,hj',ha'⟩ := L.common hp.1
  have ht : Q.PairAt F L t A j := ⟨hA,hj,hp,ha',hj'⟩
  have hn : ¬L.atTime i t := fun hi => (he.trans_lt hu).not_ge (hw.trans (ht.bounds hi))
  obtain ⟨hl,hr⟩ := (L.meets _ _).mp hm
  rcases le_total t (L.l i) with h|h
  · exact .inl ⟨⟨hj'.1.trans h,hl⟩,t,A,h,ht,he.trans_lt hu⟩
  have ht' := (lt_of_not_ge (fun hh => hn ⟨h,hh⟩)).le
  exact .inr ⟨(show L.atTime j (L.r i) from ⟨hr,ht'.trans hj'.2⟩).flip,
    -t,A,neg_le_neg ht',ht.flip,he.trans_lt hu⟩

theorem tall_end (L : Line Q.X) (hB : B ∈ Q.H)
    (hm : Q.X.Meet i B) (hu : Q.v F B < w) (hw : w ≤ Q.M F i) :
    Q.tallTrace F L (L.l i) w B ∨ Q.tallTrace F L.rev (L.rev.l i) w B := by
  rcases Q.v_witness F B with he|⟨j,hj,hp,he⟩
  · exact False.elim (hu.not_ge (((hw.trans (Q.M_le F i)).trans (s_upper hB hm)).trans_eq he.symm))
  obtain ⟨t,hj',ha'⟩ := L.common hp.1
  have ht : Q.PairAt F L t B j := ⟨hB,hj,hp,ha',hj'⟩
  have hn : ¬L.atTime i t := fun hi => (he.trans_lt hu).not_ge (hw.trans (ht.bounds hi))
  obtain ⟨hl,hr⟩ := (L.meets _ _).mp hm
  rcases le_total t (L.l i) with h|h
  · exact .inl ⟨⟨ha'.1.trans h,hl⟩,t,j,h,ht,he.trans_lt hu⟩
  have ht' := (lt_of_not_ge (fun hh => hn ⟨h,hh⟩)).le
  exact .inr ⟨(show L.atTime B (L.r i) from ⟨hr,ht'.trans ha'.2⟩).flip,
    -t,j,neg_le_neg ht',ht.flip,he.trans_lt hu⟩

theorem no_clash (hf : F ⊆ Q.floor) (hi : L.atTime i t)
    {v : ℚ} (hj : Q.floorTrace F L t w j) (hB : Q.tallTrace F L t v B)
    (hh : v ≤ Q.h j) (hw : w ≤ Q.M F i) (hv : v ≤ Q.M F i) : False := by
  obtain ⟨hp,hp'⟩ := clash hf hj hB hh
  exact hp'.not_ge ((max_le hw hv).trans (hp.bounds hi))

structure Order (Q : Data ι) (F : Finset ι) (L : Line Q.X) (i j B : ι) : Prop where
  left : Q.floorTrace F L (L.l i) (β*Q.M F i) j
  right : Q.tallTrace F L.rev (L.rev.l i) (β*Q.M F i) B

theorem oriented (L : Line Q.X) (hf : F ⊆ Q.floor) (hi : i ∈ Q.S)
    (hj : Q.threatens F i j) (hB : Q.blocks F i B) :
    Q.Order F L i j B ∨ Q.Order F L.rev i j B := by
  have hh : β*Q.M F i ≤ Q.h j :=
    (mul_le_mul_of_nonneg_right (by norm_num [β,big] : β ≤ big) (M_pos hi hf).le).trans hj.2.2.1
  have hw : β*Q.M F i ≤ Q.M F i :=
    mul_le_of_le_one_left (M_pos hi hf).le (by norm_num [β])
  rcases floor_end L hj.1 hf hj.2.1 hj.2.2.2 hw with h₁|h₁ <;>
    rcases tall_end L hB.1 hB.2.1 hB.2.2 hw with h₂|h₂
  · exact (no_clash hf (L.left _) h₁ h₂ hh hw hw).elim
  · exact .inl ⟨h₁,h₂⟩
  · exact .inr ⟨h₁,by rw [Line.rev_rev]; exact h₂⟩
  · exact (no_clash hf (L.rev.left _) h₁ h₂ hh hw hw).elim

end Data
end
end SAP.Quantitative.Owner
