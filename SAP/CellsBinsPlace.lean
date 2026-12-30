/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsMesh

@[expose] public section

/-! Locate each image or reserve point in a whole cell. Its true endpoints fit and its width pays both smallness tests. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

set_option exponentiation.threshold 2048

def Regular (i : ι) (p : Cell) :=
  Q.D i = p.1 ∧ mesh.source p.2 ≤ Q.location i ∧
  Q.location i < (mesh.source p.2:ℝ) + mesh.step p.2.1

structure Use (i : ι) (p : Cell) : Prop where
  near : Q.Near i
  band : mesh.γ^2*(2*Q.scale i)/32 ≤ pow2 p.2.1 ∧ pow2 p.2.1 ≤ 2*Q.scale i
  small : Q.X.height i ≤ Cells.delta accuracy * mesh.width p.2.1
  short : Q.X.height i ≤ rate/8*mesh.step p.2.1
  inRange : mesh.right p.2 ≤ Q.P.r
  free : Q.Free i p.1 (mesh.left p.2) (mesh.right p.2)
  source : Q.Regular i p ∨ Q.z i ≤ ((rate/8*mesh.step p.2.1:ℚ):ℝ)

variable {Q} {A i : ι} {d : Bool} {x : ℝ} {p : Cell}

theorem available_le (hA : A ∈ Q.H) (d : Bool) : Q.available d A ≤ Q.P.r := by
  apply le_trans _ (propsH hA).2.2.2
  have he := Q.room_sum A
  apply Rat.cast_le (K := ℝ) |>.mp
  unfold available
  split
  · have hh := cover_lower hA
    have hu := v_nonneg hA
    unfold δ at hh
    linarith only [hh,hu,he]
  · have hh := room_lower hA
    have hb := (band_bounds hA).1
    unfold small at hb
    unfold δ at hh
    linarith only [hh,hb,he,(propsH hA).2.2.1]

theorem Free.limit (hi : Q.Near i) {l u : ℝ} (h : Q.Free i d l u) : u ≤ Q.P.r := by
  obtain ⟨A,hA⟩ := hi.2
  have ht := alive.mp hA
  exact (h.room A ht).trans (Rat.cast_le.mpr (available_le ht.1 _))

theorem suggest (hi : Q.Near i) (h : Q.Target i d x) :
    ∃ c, mesh.Location (2*Q.scale i) x c ∧ c.2.val ≠ mesh.n := by
  have hp := scale_pos hi
  have hh : 0 < 2*Q.scale i := mul_pos (by norm_num) (Rat.cast_pos (K := ℝ) |>.mp hp)
  apply mesh.normal_index hh
  · have he := h.lo
    unfold tiny at he
    norm_num [mesh]
    linarith only [he]
  · simpa only [Rat.cast_mul,Rat.cast_ofNat] using h.hi

theorem point_upper {c : mesh.Cell}
    (loc : mesh.Location (2*Q.scale i) x c) (hc : c.2.val ≠ mesh.n) :
    x ≤ 4*(pow2 c.1:ℝ) := by
  have hu := Rat.cast_le (K := ℝ) |>.mpr (mesh.band c).2
  rw [Tiny.succ,Grid.right] at hu
  push_cast at hu
  have he := (loc.displacement hc).1
  have hg : (mesh.γ:ℝ) = 1/2^450 := by norm_num [mesh]
  rw [hg] at hu he
  linarith only [he,hu,Rat.cast_pos (K := ℝ) |>.mpr (positive c.1),
    Rat.cast_pos (K := ℝ) |>.mpr (mesh.width_pos c.1)]

theorem locate (hr : 2*Q.P.r < Q.X.capacity) (hi : Q.Near i) :
    ∃ p, Q.Use i p := by
  obtain ⟨d,x,h⟩ := target hr hi
  obtain ⟨c,loc,hc⟩ := suggest hi h
  have hu := point_upper (Q := Q) (i := i) loc hc
  have hlo := (loc.displacement hc).1
  have hhi := (loc.displacement hc).2
  have hpos := Rat.cast_pos (K := ℝ) |>.mpr (positive c.1)
  have he : Q.X.height i ≤ (1/2^1596)*pow2 c.1 := by
    apply Rat.cast_le (K := ℝ) |>.mp
    push_cast
    have ht := (propsS hi.1).2.2.2
    norm_num at ht ⊢
    linarith only [ht,h.size,hu,hpos]
  have hs : Q.X.height i ≤ rate/8 * mesh.step c.1 := by
    apply le_trans _ (sub_width c.1)
    exact he.trans (mul_le_mul_of_nonneg_right (by norm_num) (positive c.1).le)
  refine ⟨(d,c),hi,⟨loc.scale,loc.bound⟩,he.trans (cap_width _),hs,
    Rat.cast_le.mp (hhi.trans (h.free.limit hi)),⟨?_,?_⟩,?_⟩
  · exact fun A hA => hhi.trans (h.free.room A hA)
  · intro ha j hj
    exact (h.free.clear ha j hj).imp (fun hh => hhi.trans hh) (fun hh => hh.trans hlo)
  · rcases h.source with ⟨hd,hx⟩|hs
    · exact .inl ⟨hd,by rw [hx]; exact loc.lower,by rw [hx]; exact loc.upper⟩
    right
    apply le_trans _ (Rat.cast_le (K := ℝ) |>.mpr (sub_width c.1))
    push_cast
    norm_num at hs ⊢
    linarith only [hs,hpos,hu]

end View
end
end SAP.Quantitative.Saturation
