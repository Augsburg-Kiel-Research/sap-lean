/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepListFrames

@[expose] public section

/-! The zero-slack layer retains at most one floor record. Every ordinary frame belongs to the same constant-exponent enumeration. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


structure Bottom (D : Job X m) (g : ℤ) : Prop where
  height : ∀ i, level D.a (g+1) ≤ X.height i
  scalar : ∀ x ∈ scalars X D.R, 0 < x → level D.a (g+1) ≤ x

abbrev maxActors : ℕ := max 1 (3 * ((budget+1)*budget))

namespace Sample
variable (h : Sample D.T D.R D.M L w)
include h

theorem zero_frame (ho : L.Ordinary D.T D.R (level D.a (g+1)) t) (hb : Bottom D g) :
    (L.projection D.T D.R w 0 t).floor.card ≤ 1 := by
  have he : L.slack D.T D.R t = 0 := le_antisymm
    (le_of_not_gt (fun hl => ho.2.not_ge (hb.scalar _ (slack_list (D := D)) hl)))
    (h.physical.slack_ge _ h.hr _)
  have active {j} (hj : j ∈ L.F) (he' : L.extended D.T D.R j t) :
      Here D.T j t ∧ L.bottom j ≤ 0 := by
    refine ⟨?_,(h.physical.walls _ hj).2.1.trans ((he'.least h.physical h.hr hj).trans_eq he)⟩
    by_contra hn
    apply he'.outside hn
    refine ⟨ho.1,?_⟩
    have hh := (h.physical.width_bounds D.T h.hr t).2
    linarith only [hh,he,X.pos j]
  refine card_le_one.mpr ?_
  intro f hf z hz
  obtain ⟨j,hj,hj',_,rfl⟩ := projection_floor.mp hf
  obtain ⟨k,hk,hk',_,rfl⟩ := projection_floor.mp hz
  have hh : j = k := by
    by_contra hn
    obtain ⟨ha,hb'⟩ := active hj hj'
    obtain ⟨hc,hd⟩ := active hk hk'
    rcases h.physical.stack _ hj _ hk hn (ha.meet hc) with h'|h' <;>
      linarith only [h',hb',hd,(h.physical.body _ hj).1,(h.physical.body _ hk).1,
        X.pos j,X.pos k]
  rw [hh]

end Sample

structure Scale (D : Job X m) (x y : ℚ) (g : ℤ) : Prop where
  proper : Proper D.a g x y
  first : x = 0 → Bottom D g

omit [LinearOrder ι] in
theorem upperScale (D : Job X m) (g : ℤ) :
    Scale D (cutoff D.a g) (level D.a g) g :=
  ⟨.inr ⟨rfl,rfl⟩,fun h => False.elim ((cutoff_pos _ _).ne' h)⟩

namespace Sample
variable (h : Sample D.T D.R D.M L w)
include h

theorem size (ho : L.Ordinary D.T D.R (level D.a (g+1)) t) (ha : Scale D x y g) :
    (L.projection D.T D.R w x t).floor.card ≤ maxActors := by
  rcases ha.proper with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (h.zero_frame ho (ha.first rfl)).trans (le_max_left _ _)
  exact (projection_size _ h.physical h.hr ho.2).trans (le_max_right _ _)

theorem ordinary_ready (ho : L.Ordinary D.T D.R (level D.a (g+1)) t) (ha : Scale D x y g)
    (ht : t < m) (hh : y ≤ L.slack D.T D.R t) :
    let e := L.projection D.T D.R w x t
    e ∈ D.frameList maxActors ∧ ready D x y g e ∧ X.value (L.paid w t) = e.pay X := by
  intro e
  have hp := h.properPanel (l := t) (v := t+1) ha.proper (Nat.lt_succ_self t) ht
    (by intro s hl hu; rw [show s = t by omega]; exact hh)
  have he := (projected_ordinary (w := w) (x := x)).mpr ho
  refine ⟨h.frame_list ht (h.size ho ha),⟨hp.checked _ le_rfl le_rfl,he.1,hh,ho.2,
    hp.large _ le_rfl le_rfl⟩,?_⟩
  unfold e
  rcases ha.proper with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Frame.pay,projection_names h.witnesses (fun _ _ _ => (X.pos _).le)]
  exact (h.projection_pay hh le_rfl).symm

end Sample

end Scene
end SAP.Quantitative.Saturation
