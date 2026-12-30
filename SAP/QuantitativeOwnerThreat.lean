/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerMinima

@[expose] public section

/-!
The only other-bin obstructions that can occur are two fixed traces, independent of all bin colors.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] (Q : Data ι)

def threatens (F : Finset ι) (i j : ι) :=
  j ∈ F ∧ Q.X.Meet i j ∧ big*Q.M F i ≤ Q.h j ∧ Q.u j < β*Q.M F i

def blocks (F : Finset ι) (i A : ι) :=
  A ∈ Q.H ∧ Q.X.Meet i A ∧ Q.v F A < β*Q.M F i

def two (F : Finset ι) (i : ι) := (∃ j, Q.threatens F i j) ∧ (∃ A, Q.blocks F i A)

def danger (i : ι) := Q.floor.filter fun j =>
  Q.X.Meet i j ∧ big*Q.M Q.floor i ≤ Q.h j ∧ Q.u j < 2*β*Q.M Q.floor i

variable {Q} {i j k A : ι} {F : Finset ι} {L : Line Q.X} {t : ℤ}

theorem threatens.danger (h : Q.threatens F i j) (hf : F ⊆ Q.floor)
    (hu : Q.M F i ≤ 2*Q.M Q.floor i) : j ∈ Q.danger i := by
  refine mem_filter.mpr ⟨hf h.1,h.2.1,(mul_le_mul_of_nonneg_left (Q.M_mono i hf)
    (by norm_num [big] : 0 ≤ big)).trans h.2.2.1,?_⟩
  have hh := h.2.2.2
  unfold β at hh ⊢
  linarith only [hu,hh]

theorem danger_apart (hi : i ∈ Q.S) (hj : j ∈ Q.danger i) (hk : k ∈ Q.danger i)
    (hm : Q.X.Meet j k) : j = k := by
  obtain ⟨hj,_,hl,hu⟩ := mem_filter.mp hj
  obtain ⟨hk,_,hl',hu'⟩ := mem_filter.mp hk
  unfold big at hl hl'
  unfold β at hu hu'
  have hp := M_pos hi (Subset.refl Q.floor)
  by_contra hn
  rcases le_total (Q.h j) (Q.h k) with hh|hh
  · linarith only [hp,hl,hu',shorter hj hk hn hm hh]
  · linarith only [hp,hl',hu,shorter hk hj (Ne.symm hn) (Q.X.meet_symm hm) hh]

theorem danger_end (L : Line Q.X) (hi : i ∈ Q.S) (hj : j ∈ Q.danger i) :
    L.atTime j (L.l i) ∨ L.atTime j (L.r i) := by
  obtain ⟨hj,hm,_,hu⟩ := mem_filter.mp hj
  obtain ⟨A,hA,hp,he⟩ := u_witness (propsF hj).1
  obtain ⟨t,hj',ha'⟩ := L.common hp.1
  have hn : ¬ L.atTime i t := by
    intro ht
    have hh := M_at (Q := Q) (i := i) (A := A) (j := j) (F := Q.floor)
      ⟨hA,hj,ht.meet ha',hm,hp⟩
    unfold β at hu
    linarith only [hu,he,hh,M_pos hi (Subset.refl Q.floor)]
  obtain ⟨hx,hy⟩ := (L.meets _ _).mp hm
  unfold Line.atTime at hn hj' ⊢
  omega

theorem danger_count (L : Line Q.X) (hi : i ∈ Q.S) : (Q.danger i).card ≤ 2 := by
  let U (t : ℤ) := (Q.danger i).filter fun j => L.atTime j t
  have hu (t : ℤ) : (U t).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    exact danger_apart hi (mem_filter.mp hj).1 (mem_filter.mp hk).1
      ((mem_filter.mp hj).2.meet (mem_filter.mp hk).2)
  have he : Q.danger i ⊆ U (L.l i) ∪ U (L.r i) := by
    intro j hj
    exact mem_union.mpr ((danger_end L hi hj).imp
      (fun h => mem_filter.mpr ⟨hj,h⟩) (fun h => mem_filter.mpr ⟨hj,h⟩))
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add (hu _) (hu _)))

end Data
end
end SAP.Quantitative.Owner
