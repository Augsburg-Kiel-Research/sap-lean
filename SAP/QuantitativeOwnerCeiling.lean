/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerMarks

@[expose] public section

/-!
Ceiling requests only need release up to the cap. This lets the left trace argument use the original obstruction directly.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}
variable {c : Paint} {mark : ι → Prop}

theorem Case.ceiling_release (h : Q.Case c i j B) (ho : Q.Order (Q.selected c) L i j B)
    (hd : j ∈ Q.after L c mark) (hb : mark B) (ha : A ∈ Q.H) (hm : Q.X.Meet i A) :
    min (Q.M (Q.after L c mark) i) (κ*Q.s i/3) ≤ Q.v (Q.after L c mark) A := by
  let G := Q.after L c mark
  let w := min (Q.M G i) (κ*Q.s i/3)
  have hg := Q.after_sub L c mark
  have hw : w ≤ Q.M G i := min_le_left _ _
  have hx : w ≤ Q.h j :=
    (min_le_right _ _).trans (by unfold κ; linarith only [h.thick,Q.X.pos j])
  have hl : β*Q.M (Q.selected c) i ≤ Q.M G i :=
    (mul_le_of_le_one_left h.pos.le (by norm_num [β] : β ≤ 1)).trans (Q.M_mono i hg)
  by_contra! hle
  rcases tall_end L ha hm hle hw with he|he
  · obtain ⟨hp,he⟩ := clash (Q.sub c) ho.left (he.up hg) hx
    have hh : Q.PairAt G L (L.l i) A j := ⟨hp.tall,hd,hp.pair,hp.large,hp.floor⟩
    exact he.not_ge ((max_le hl hw).trans (hh.bounds (L.left i)))
  obtain ⟨hAt,t,k,ht,hp,he⟩ := he
  have e := unique ha h.high.1 (hAt.meet ho.right.1)
  subst A
  have hk := marked hp.small hp.tall hb hp.pair
  have hb' : L.atTime B (L.r i) := (L.reverse _ _).mp hAt
  have hkt : L.atTime k (-t) := by simpa only [Line.rev_rev,neg_neg] using hp.floor.flip
  have hk' : L.atTime k (L.r i) := hk.interval hkt hb'.1 (le_neg.mpr ht)
  have ht' : Q.PairAt G L (L.r i) B k :=
    ⟨hp.tall,hp.small,hp.pair,hb',hk'⟩
  exact he.not_ge (hw.trans (ht'.bounds (L.right i)))

theorem marked_prefix (hB : B ∈ Q.H) (hb : mark B)
    (hf : L.l B ≤ t) (hk : k ∈ Q.after L c mark) (hp : Q.Pair B k)
    {u : ℤ} (ht : t ≤ u) (hu : L.atTime k u) : L.atTime k t :=
  (marked hk hB hb hp).interval hu hf ht

theorem marked_min (hB : B ∈ Q.H) (hb : mark B)
    (hl : L.l B ≤ L.l i) (hr : L.r i ≤ L.r B)
    (hs : Q.M (Q.after L c mark) i < Q.s i) :
    ∃ k, Q.PairAt (Q.after L c mark) L (L.l i) B k ∧
      Q.r B - Q.h k = Q.M (Q.after L c mark) i := by
  rcases Q.M_witness (Q.after L c mark) i with he|⟨A,k,⟨hA,hk,hm,hn,hp⟩,he⟩
  · exact (hs.ne he).elim
  obtain ⟨t,hi',ha',hk'⟩ := L.triple hm hn (Q.X.meet_symm hp.1)
  have hm' : L.atTime B t := ⟨hl.trans hi'.1,hi'.2.trans hr⟩
  have he' := unique hA hB (ha'.meet hm')
  subst A
  exact ⟨k,⟨hB,hk,hp,⟨hl,(L.lr i).trans hr⟩,marked_prefix hB hb hl hk hp hi'.1 hk'⟩,he⟩

end Data
end
end SAP.Quantitative.Owner
