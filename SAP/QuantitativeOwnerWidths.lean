/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerListed

@[expose] public section

/-!
Two elementary clearance tests. At the opposite edge of a dominant tall task the old occupied height is tiny compared with its residual.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Layout
variable (U : Layout Q c) {i j k A B : ι}

def Free (i : ι) (d : Bool) (l r : ℚ) :=
  (∀ A ∈ Q.H, Q.X.Meet i A → r ≤ U.scene.space Q.X d A) ∧
  (d = Q.a → ∀ j ∈ U.G, Q.X.Meet i j → r ≤ U.fall j ∨ edge Q j ≤ l)

variable {U} {l r : ℚ} {d : Bool}

theorem Free.cell (h : U.Free i d l r) {p : Saturation.Cell} (he : p.1 = d)
    (hl : l ≤ Saturation.mesh.left p.2) (hr : Saturation.mesh.right p.2 ≤ r) :
    U.scene.Free Q.X i p := by
  subst d
  exact ⟨fun _ ha hm => hr.trans (h.1 _ ha hm),fun e _ hj hm =>
    (h.2 e _ hj hm).imp hr.trans (fun he => he.trans hl)⟩

theorem floor_width (U : Layout Q c) (A : ι) : U.scene.space Q.X Q.a A = U.main A := by
  simp [scene,Saturation.Scene.space]

theorem ceil_width (U : Layout Q c) (A : ι) :
    U.scene.space Q.X (!Q.a) A = Q.r A - U.main A := by
  simp [scene,Saturation.Scene.space,Saturation.Scene.cover,Saturation.Scene.r,Data.r,
    Classes.residual]

theorem original_small (hi : i ∈ Q.side d) (ha : A ∈ Q.H) (hm : Q.X.Meet i A)
    (ht : Q.room d A ≤ 1/2^49*(Q.r A:ℝ)) : Q.s i ≤ 1/2^47*Q.r A := by
  have hh := Data.access (Data.propsS (Data.side_in hi)).2.1 ha hm
  rw [Data.side_dir hi] at hh
  apply Rat.cast_le (K := ℝ) |>.mp
  push_cast
  unfold Data.z at hh
  linarith only [hh,ht,(Data.propsS (Data.side_in hi)).2.2.2.2,
    Q.X.height_pos i,Rat.cast_pos (K := ℝ) |>.mpr (Data.propsH ha).2.2.1]

theorem below_tall (U : Layout Q c) (hi : i ∈ Q.side Q.a) (ha : A ∈ Q.H)
    (hm : Q.X.Meet i A) :
    (1-κ)*Q.s i ≤ U.main A := by
  have hr := (Data.propsH ha).2.2.1
  by_cases hh : Q.major A
  · rw [U.main_major hh]
    have hx := (U.roof A ha).2.2
    have hu := Data.s_upper ha hm
    unfold κ at hx ⊢
    linarith only [hr,hx,hu]
  have hs := original_small hi ha hm ((Data.minor ha hh).le.trans
    (mul_le_mul_of_nonneg_right fraction_le (Rat.cast_nonneg.mpr hr.le)))
  apply le_trans _ (U.clearance ha).1
  unfold κ
  linarith only [hs,hr,mul_le_mul_of_nonneg_right U.scale.1 hr.le]

theorem above_tall (U : Layout Q c) (ha : A ∈ Q.H)
    (hl : r ≤ U.d*Q.v U.G A) (hr : r ≤ κ*Q.r A/3) : r ≤ U.scene.space Q.X (!Q.a) A := by
  rw [U.ceil_width]
  by_cases hh : Q.major A
  · rw [U.main_major hh,sub_sub_cancel]
    exact (le_min hl hr).trans (U.roof A ha).1
  rw [U.main_minor hh]
  have hp := (Data.propsH ha).2.2.1
  unfold κ at hr
  linarith only [hr,hp,mul_le_mul_of_nonneg_right U.scale.2 hp.le]

theorem free_ceiling (U : Layout Q c)
    (h : ∀ A ∈ Q.H, Q.X.Meet i A → r ≤ U.scene.space Q.X (!Q.a) A) :
    U.Free i (!Q.a) l r :=
  ⟨h,fun he => False.elim (Bool.not_ne_self _ he)⟩

theorem free_floor (U : Layout Q c) (hi : i ∈ Q.side Q.a) (hr : r ≤ (1-κ)*Q.s i)
    (h : ∀ j ∈ U.G, Q.X.Meet i j → r ≤ U.fall j ∨ edge Q j ≤ l) :
    U.Free i Q.a l r :=
  ⟨fun A ha hm => (hr.trans (U.below_tall hi ha hm)).trans_eq (U.floor_width A).symm,
    fun _ => h⟩

end Layout
end
end SAP.Quantitative.Owner
