/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsPairs

@[expose] public section

/-! The least paired slack of a tall task and its two rounded clearances. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

def slacks (A : ι) := insert (Q.r A)
  ((Q.F.filter (Q.Pair A)).image fun j => Q.r A - Q.X.height j)
def v (A : ι) := (Q.slacks A).min' (insert_nonempty _ _)
def band (A : ι) := if Q.major A then Q.r A else
  if Q.minor A then Q.r A / 2^96 else Q.normal A
def cover (A : ι) := if Q.major A then pad (Q.v A) ((1-err)*Q.other A)
  else Q.r A - Q.band A
def room (A : ι) := Q.r A - Q.cover A

variable {Q} {A j : ι}

theorem v_le (Q : View ι) (A : ι) : Q.v A ≤ Q.r A := min'_le _ _ (mem_insert_self _ _)
theorem v_at (hj : j ∈ Q.F) (hp : Q.Pair A j) : Q.v A ≤ Q.r A - Q.X.height j := by
  apply min'_le
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hp⟩,rfl⟩

theorem v_witness (Q : View ι) (A : ι) : Q.v A = Q.r A ∨
    ∃ j ∈ Q.F, Q.Pair A j ∧ Q.r A - Q.X.height j = Q.v A := by
  rcases mem_insert.mp (min'_mem (Q.slacks A) (insert_nonempty _ _)) with h|h
  · exact .inl h
  obtain ⟨j,hj,h⟩ := mem_image.mp h
  exact .inr ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,h⟩

theorem v_lower (hA : A ∈ Q.H) : Q.other A ≤ Q.v A := by
  rcases Q.v_witness A with h|⟨j,hj,hp,h⟩
  · rw [h]
    linarith only [(tall_bounds hA).1,(tall_bounds hA).2.2]
  rw [← h,Rat.cast_sub]
  linarith only [original hj hA hp.1,(ranges hj).1,(tall_bounds hA).2.2]

theorem v_nonneg (hA : A ∈ Q.H) : 0 ≤ (Q.v A:ℝ) :=
  (tall_bounds hA).2.1.trans (v_lower hA)

theorem major_room (hm : Q.major A) :
    Q.band A = Q.r A ∧ Q.cover A = pad (Q.v A) ((1-err)*Q.other A) :=
  ⟨ite_eq_left hm,ite_eq_left hm⟩

theorem minor_room (hm : Q.minor A) :
    (Q.band A:ℝ) = small*Q.r A ∧ Q.room A = Q.band A := by
  have hn : ¬Q.major A := fun h => not_le.mpr hm.2 h.2
  rw [room,cover,ite_eq_right hn,sub_sub_cancel]
  exact ⟨by rw [band,ite_eq_right hn,ite_eq_left hm]; unfold small; push_cast; ring,rfl⟩

theorem plain_room (hm : A ∉ Q.Hf) : Q.band A = Q.normal A ∧ Q.room A = Q.band A := by
  have hn : ¬Q.major A := fun h => hm h.1
  have he : ¬Q.minor A := fun h => hm h.1
  rw [room,cover,ite_eq_right hn,sub_sub_cancel]
  exact ⟨by rw [band,ite_eq_right hn,ite_eq_right he],rfl⟩

theorem band_bounds (hA : A ∈ Q.H) : small*Q.r A ≤ Q.band A ∧ Q.band A ≤ Q.r A := by
  have hr := (propsH hA).2.2.1
  have hk : small*Q.r A ≤ Q.r A := mul_le_of_le_one_left hr.le (by norm_num [small])
  rcases Q.labels A with h|h|h
  · rw [(major_room h).1]
    exact ⟨hk,le_rfl⟩
  · exact ⟨(minor_room h).1.ge,Rat.cast_le.mp ((minor_room h).1.le.trans hk)⟩
  · rw [(plain_room h).1]
    exact ⟨(normal_spec hA).lo,Rat.cast_le.mp ((normal_spec hA).hi.trans
      (mul_le_of_le_one_left hr.le (by norm_num [δ])))⟩

theorem cover_pad (hA : A ∈ Q.H) (hm : Q.major A) :
    Padded (Q.v A) ((1-err)*Q.other A) (Q.cover A) := by
  rw [(major_room hm).2]
  have he := (tall_bounds hA).2.1
  exact pad_spec (mul_nonneg (by rw [err_eq]; norm_num) he)
    ((mul_le_of_le_one_left he (by rw [err_eq]; norm_num)).trans (v_lower hA))

theorem cover_upper (hA : A ∈ Q.H) (hm : Q.major A) :
    (Q.cover A:ℝ) ≤ Q.v A ∧ (Q.cover A:ℝ) ≤ 3*δ*Q.r A := by
  have hv := Rat.cast_le (K := ℝ) |>.mpr (Q.v_le A)
  have he := (cover_pad hA hm).upper
  have hh := main_bound hA hm
  rw [err_eq] at he
  unfold δ at hh he ⊢
  constructor <;> linarith only [he,hh,hv,v_lower hA,(tall_bounds hA).2.1]

theorem room_lower (hA : A ∈ Q.H) : (1-3*δ)*Q.band A ≤ Q.room A := by
  have hl := (band_bounds hA).1
  have hb : (0:ℝ) ≤ Q.band A :=
    (mul_nonneg (by norm_num [small]) (propsH hA).2.2.1.le).trans hl
  rcases Q.labels A with h|h|h
  · rw [(major_room h).1,room,Rat.cast_sub]
    linarith only [(cover_upper hA h).2]
  · rw [(minor_room h).2]
    exact mul_le_of_le_one_left hb (by norm_num [δ])
  · rw [(plain_room h).2]
    exact mul_le_of_le_one_left hb (by norm_num [δ])

theorem room_sum (Q : View ι) (A : ι) : (Q.room A:ℝ) + Q.cover A = Q.r A := by
  rw [room,Rat.cast_sub,sub_add_cancel]

theorem cover_lower (hA : A ∈ Q.H) : δ*Q.v A ≤ Q.cover A := by
  have hv := Rat.cast_le (K := ℝ) |>.mpr (Q.v_le A)
  have hr := (propsH hA).2.2.1
  have he := Q.room_sum A
  rcases Q.labels A with h|h|h
  · exact (le_add_of_nonneg_left (mul_nonneg (by rw [err_eq]; norm_num)
      (tall_bounds hA).2.1)).trans (cover_pad hA h).lower
  · rw [(minor_room h).2,(minor_room h).1] at he
    unfold small at he
    unfold δ
    linarith only [he,hv,hr]
  · rw [(plain_room h).2,(plain_room h).1] at he
    have hh := (normal_spec hA).hi
    unfold δ at hh ⊢
    linarith only [he,hh,hv]

end View
end
end SAP.Quantitative.Saturation
