/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsPlace

@[expose] public section

/-! One fractional assignment per name, including both original sides of every relocation. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

open Cells
variable {Q} {p : Cell} {t : ℚ} {U : Finset ι} {i j : ι}

theorem close (hi : Q.Regular i p) (hj : Q.Regular j p) (he : Q.b i ≤ Q.b j) :
    Q.b j - Q.b i ≤ (((1+2*rate)*mesh.step p.2.1:ℚ):ℝ) := by
  have hh : (1-err)*(Q.b j-Q.b i) ≤ Q.location j-Q.location i := by
    unfold location
    rw [hi.1,hj.1]
    exact increase p.1 he
  have hp := Rat.cast_pos (K := ℝ) |>.mpr (mesh.step_pos p.2.1)
  push_cast
  rw [rate_eq,err_eq]
  rw [err_eq] at hh
  linarith only [hh,hi.2.1,hj.2.2,hp]

theorem regular_load (ht : ∀ i ∈ U, Q.X.Active i t)
    (hu : ∀ i ∈ U, Q.Use i p) (hr : ∀ i ∈ U, Q.Regular i p) :
    U.sum Q.X.height ≤ (1+5/2*rate)*mesh.step p.2.1 := by
  have hw := mesh.step_pos p.2.1
  have hp : 0 < rate := by norm_num [rate]
  rcases U.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; positivity
  obtain ⟨i,hi,hl⟩ := U.exists_min_image Q.b h
  have hs : U ⊆ Q.P.s := fun _ h => (propsS (hu _ h).near.1).2.2.1
  have hb (j : ι) (hj : j ∈ U) : inward Q.X Q.y p.1 j = Q.b j := by
    rw [b,(hr j hj).1]
  apply slot_volume (bottom := Q.b i) (inward_fits Q.hy p.1) hs ht (by positivity)
  · intro j hj
    rw [hb j hj]
    exact hl j hj
  intro j hj
  rw [hb j hj]
  have hc := close (hr i hi) (hr j hj) (hl j hj)
  have he := Rat.cast_le (K := ℝ) |>.mpr (hu j hj).short
  push_cast at hc he ⊢
  linarith only [hc,he,mul_pos (Rat.cast_pos (K := ℝ) |>.mpr hp) (Rat.cast_pos (K := ℝ) |>.mpr hw)]

theorem moved_load (ht : ∀ i ∈ U, Q.X.Active i t) (hu : ∀ i ∈ U, Q.Use i p)
    (hr : ∀ i ∈ U, ¬ Q.Regular i p) :
    U.sum Q.X.height ≤ rate/4*mesh.step p.2.1 := by
  have hw := mesh.step_pos p.2.1
  have hp : 0 < rate := by norm_num [rate]
  have bound (d : Bool) (V : Finset ι) (hv : V ⊆ U) (hd : ∀ i ∈ V, Q.D i = d) :
      V.sum Q.X.height ≤ rate/8*mesh.step p.2.1 := by
    have hs : V ⊆ Q.P.s := fun _ h => (propsS (hu _ (hv h)).near.1).2.2.1
    have hf := inward_fits Q.hy d
    apply slot_volume (bottom := 0) hf hs (fun _ h => ht _ (hv h))
      (by positivity) (fun _ h => hf.bottom _ (hs h))
    intro i hi
    rw [zero_add,←hd i hi]
    exact (hu i (hv hi)).source.resolve_left (hr _ (hv hi))
  have h₀ := bound true (U.filter fun i => Q.D i = true) (filter_subset _ _)
    (fun _ hi => (mem_filter.mp hi).2)
  have h₁ := bound false (U.filter fun i => ¬Q.D i = true) (filter_subset _ _)
    (fun _ hi => Bool.eq_false_iff.mpr (mem_filter.mp hi).2)
  rw [← sum_filter_add_sum_filter_not U (fun i => Q.D i = true)]
  linarith only [h₀,h₁]

theorem load (ht : ∀ i ∈ U, Q.X.Active i t) (hu : ∀ i ∈ U, Q.Use i p) :
    weight * U.sum Q.X.height ≤ mesh.width p.2.1 := by
  let V := U.filter fun i => Q.Regular i p
  let W := U.filter fun i => ¬ Q.Regular i p
  have hv : V ⊆ U := filter_subset _ _
  have hw : W ⊆ U := filter_subset _ _
  have h₀ := regular_load (U := V) (fun i h => ht i (hv h)) (fun i h => hu i (hv h))
    (fun _ hi => (mem_filter.mp hi).2)
  have h₁ := moved_load (U := W) (fun i h => ht i (hw h)) (fun i h => hu i (hw h))
    (fun _ hi => (mem_filter.mp hi).2)
  have he : V.sum Q.X.height + W.sum Q.X.height = U.sum Q.X.height :=
    sum_filter_add_sum_filter_not _ _ _
  apply le_trans _ (mass_width _)
  apply mul_le_mul_of_nonneg_left _ weight_pos.le
  linarith only [h₀,h₁,he,mul_pos (show 0 < rate by norm_num [rate]) (mesh.step_pos p.2.1)]

variable {κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

def part (s : Finset ι) (f : ι → Option κ) (i : ι) (c : κ) :=
  if i ∈ s ∧ f i = some c then weight else 0

theorem assign (place : κ → Cell) (permit : ι → κ → Prop)
    (ho : ∀ i ∈ U, ∃ d, Q.Use i (place d) ∧ permit i d) :
    ∃ x, Fractional Q.X (fun d => mesh.width (place d).2.1) accuracy x ∧
      (∀ i, (if i ∈ U then weight*Q.X.profit i else 0) = ∑ c, Q.X.profit i*x i c) ∧
      ∀ i d, 0 < x i d → permit i d := by
  let f (i : ι) := if h : i ∈ U then some (ho i h).choose else none
  have chose (i : ι) (hi : i ∈ U) (d : κ) (hd : f i = some d) :
      Q.Use i (place d) ∧ permit i d := by
    have he : (ho i hi).choose = d := by simpa [f,hi] using hd
    exact he ▸ (ho i hi).choose_spec
  have one (i) (hi : i ∈ U) (d : κ) :
      part U f i d = if (ho i hi).choose = d then weight else 0 := by
    simp [part,f,hi]
  have ok (i d) (h : 0 < part U f i d) : Q.Use i (place d) ∧ permit i d := by
    unfold part at h
    split at h
    next ha => exact chose i ha.1 d ha.2
    next => contradiction
  refine ⟨part U f,⟨fun _ => mesh.width_pos _,?_,?_,?_,?_⟩,?_,fun i d h => (ok i d h).2⟩
  · exact fun _ _ => ite_nonneg weight_pos.le le_rfl
  · intro i
    by_cases hi : i ∈ U
    · simpa [one i hi] using weight_le
    · simp [part,hi]
  · intro i d hd
    exact (ok i d hd).1.small
  · intro d t
    let V := univ.filter (fun i => (i ∈ U ∧ f i = some d) ∧ Q.X.Active i t)
    have ht (i) (hi : i ∈ V) := (mem_filter.mp hi).2
    have he : (∑ i, part U f i d * demand Q.X t i) = weight*V.sum Q.X.height := by
      unfold V
      rw [mul_sum,sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [part,demand]
      split <;> split <;> simp_all
    rw [he]
    exact load (fun i hi => (ht i hi).2)
      (fun i hi => (chose i (ht i hi).1.1 d (ht i hi).1.2).1)
  · intro i
    by_cases hi : i ∈ U
    · simp [one i hi,hi,mul_comm]
    · simp [part,hi]

end View
end
end SAP.Quantitative.Saturation
