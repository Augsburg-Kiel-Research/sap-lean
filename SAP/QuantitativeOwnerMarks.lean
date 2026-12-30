/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerFloor

@[expose] public section

/-!
The owner of an explicit task is the first tall task it pairs with. Surviving partners of a marked tall task must cover its first slot.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] (Q : Data ι) (L : Line Q.X)

def owned (j A : ι) := A ∈ Q.H ∧ Q.Pair A j ∧
  ∀ B ∈ Q.H, Q.Pair B j → L.l A ≤ L.l B

def owner (j : ι) := if h : ∃ A, Q.owned L j A then h.choose else j

def after (c : Paint) (mark : ι → Prop) :=
  (Q.selected c).filter fun j => ¬mark (Q.owner L j)

variable {Q L} {i j k A B : ι} {c : Paint} {mark : ι → Prop}

theorem first (L : Line Q.X) (hj : j ∈ Q.floor) : Q.owned L j (Q.owner L j) := by
  have hex : ∃ A, Q.owned L j A := by
    obtain ⟨A,hA,hp,_⟩ := u_witness (propsF hj).1
    let V := Q.H.filter (fun B => Q.Pair B j)
    obtain ⟨B,hB,he⟩ := exists_min_image V L.l ⟨A,mem_filter.mpr ⟨hA,hp⟩⟩
    exact ⟨B,(mem_filter.mp hB).1,(mem_filter.mp hB).2,
      fun A ha hp => he A (mem_filter.mpr ⟨ha,hp⟩)⟩
  rw [owner,dite_eq_left hex]
  exact hex.choose_spec

theorem after_sub (Q : Data ι) (L : Line Q.X) (c : Paint) (mark : ι → Prop) :
    Q.after L c mark ⊆ Q.selected c := filter_subset _ _

theorem marked (hj : j ∈ Q.after L c mark) (hB : B ∈ Q.H) (hm : mark B)
    (hp : Q.Pair B j) : L.atTime j (L.l B) := by
  obtain ⟨hf,hn⟩ := mem_filter.mp hj
  obtain ⟨ha,he,hu⟩ := first L (Q.sub c hf)
  have hlo := hu B hB hp
  have hh : L.r (Q.owner L j) < L.l B := by
    apply lt_of_not_ge
    intro hl
    have e := unique ha hB ((L.meets _ _).mpr ⟨hlo.trans (L.lr _),hl⟩)
    exact hn (e.symm ▸ hm)
  exact ⟨((L.meets _ _).mp he.1).1.trans hh.le,((L.meets _ _).mp hp.1).2⟩

theorem Order.different (ho : Q.Order (Q.selected c) L i j B) (hi : i ∈ Q.S) :
    Q.owner L j ≠ B := by
  obtain ⟨hl,t,A,ht,hp,he⟩ := ho.left
  have hu := (first L (Q.sub c hp.small)).2.2 _ hp.tall hp.pair
  intro eq
  rw [eq] at hu
  obtain ⟨hb,_,_,_,hp',_⟩ := ho.right
  have hr : L.atTime B (L.r i) := (L.reverse _ _).mp hb
  have hB : L.atTime B t := ⟨hu.trans hp.large.1,(ht.trans (L.lr _)).trans hr.2⟩
  have hAB := unique hp.tall hp'.tall (hp.large.meet hB)
  subst A
  have ht' : Q.PairAt (Q.selected c) L (L.l i) B j :=
    ⟨hp.tall,hp.small,hp.pair,hB.interval hr ht (L.lr i),hl⟩
  exact he.not_ge ((mul_le_of_le_one_left (M_pos hi (Q.sub c)).le
    (by norm_num [β] : β ≤ 1)).trans (ht'.bounds (L.left _)))

end Data
end
end SAP.Quantitative.Owner
