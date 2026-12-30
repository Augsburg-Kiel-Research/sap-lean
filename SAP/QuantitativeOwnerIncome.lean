/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerNormalized
public import SAP.CellsSweepDue

@[expose] public section

/-!
The comparison payment for a sweep level is the central payment plus every retained credit at this level or higher.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation Cells
open Tiny.Layer (contained)
open Path.Sweep (Here)
variable {ι : Type} [LinearOrder ι] {Q : Data ι} {c : Paint} {U : Layout Q c}
namespace Trial
variable (T : Trial U) {m : ℕ} (S : Schedule Q.X m) {a l v : ℕ} {g : ℤ}


def income (a : ℕ) (g : ℤ) (i : ι) :=
  Cutoff.payment Q.P i + (1-11*accuracy)*
    (if i ∈ T.keep a ∧ g ≤ Palette.rank a (U.size i) then T.prize i else 0)

def region (a : ℕ) (g : ℤ) (l v : ℕ) :=
  (T.groupSet a g).filter (contained S l v)

variable [Fintype ι]

theorem credit_step (a : ℕ) (g : ℤ) (l v : ℕ) :
    Tiny.Layer.credit S (T.income a g) l v =
      Tiny.Layer.credit S (T.income a (g+1)) l v + (1-11*accuracy)*(T.region S a g l v).sum T.prize := by
  have he (i : ι) :
      T.income a g i = T.income a (g+1) i + (1-11*accuracy)*
        (if i ∈ T.groupSet a g then T.prize i else 0) := by
    simp only [income,groupSet,mem_filter]
    rcases lt_trichotomy (Palette.rank a (U.size i)) g with h|h|h
    · simp [h.not_ge,h.ne,show ¬g+1 ≤ Palette.rank a (U.size i) by omega]
    · simp [h]
    simp [h.le,h.ne',show g+1 ≤ Palette.rank a (U.size i) by omega]
  rw [funext he,Tiny.Layer.credit_add,Tiny.Layer.credit_mul]
  congr 2
  rw [Tiny.Layer.credit,region,sum_filter]
  rw [← sum_filter_of_ne (s := univ) (p := (· ∈ T.groupSet a g))
    (f := fun i => if contained S l v i then
      (if i ∈ T.groupSet a g then T.prize i else 0) else 0)
    (by intro i _ h; by_contra he; simp [he] at h)]
  rw [show univ.filter (· ∈ T.groupSet a g) = T.groupSet a g by ext; simp]
  exact sum_congr rfl fun i hi => by simp [hi]

theorem local_fraction (ha : a ∈ range Cutoff.n) (g : ℤ) (l v : ℕ) :
    ∃ x, Fractional Q.X (Palette.board S Q.P.r a g).width accuracy x ∧
      (∀ i p, 0 < x i p → Scene.inside S l (v-1) i ∧
        U.scene.Permit Q.X a g i (Palette.index Q.P.r a g p).val) ∧
      Tiny.Layer.credit S (T.income a g) l v ≤ Tiny.Layer.credit S (T.income a (g+1)) l v +
        (1-11*accuracy)*fractionalValue Q.X x := by
  let Z : Rack := ⟨Q.P.r,a,g,ha⟩
  have hs : T.region S a g l v ⊆ T.tasks :=
    (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
  have h (i : ι) (hi : i ∈ T.region S a g l v) : U.Good Z i := by
    have hg := mem_filter.mp (mem_filter.mp hi).1
    exact ⟨T.small (hs hi),(mem_filter.mp hg.1).2,hg.2,rfl⟩
  obtain ⟨x,hx,hv,hp⟩ := T.fractional_support hs h
  refine ⟨x,hx,?_,by rw [T.credit_step S,hv]⟩
  intro i p h
  obtain ⟨hi,hp⟩ := hp i p h
  obtain ⟨hl,hu⟩ := (mem_filter.mp hi).2
  exact ⟨⟨hl,Nat.le_sub_one_of_lt hu⟩,hp⟩

end Trial
end
end SAP.Quantitative.Owner
