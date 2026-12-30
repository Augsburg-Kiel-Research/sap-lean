/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerMeshCover

@[expose] public section

/-!
Whole cells available in one retained rank.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
set_option exponentiation.threshold 2048

structure Rack where
  R : ℚ
  a : ℕ
  g : ℤ
  ha : a ∈ range Cutoff.n

namespace Rack
variable (Z : Rack)
abbrev Id := Fin (Palette.palette Z.R Z.a Z.g).card
def slot (p : Z.Id) := (Palette.index Z.R Z.a Z.g p).val
def width (p : Z.Id) := Palette.width (Z.slot p)
def left (p : Z.Id) := Saturation.mesh.left (Z.slot p).2
def right (p : Z.Id) := Saturation.mesh.right (Z.slot p).2
def dir (p : Z.Id) := (Z.slot p).1

def cells (d : Bool) (l r : ℚ) : Finset Z.Id :=
  univ.filter fun p => Z.dir p = d ∧ l ≤ Z.left p ∧ Z.right p ≤ r

theorem width_pos (p : Z.Id) : 0 < Z.width p := Saturation.mesh.width_pos _
theorem right_eq (p : Z.Id) : Z.right p = Z.left p + Z.width p := rfl
theorem left_lt (p : Z.Id) : Z.left p < Z.right p := lt_add_of_pos_right _ (Z.width_pos p)
theorem left_pos (p : Z.Id) : 0 < Z.left p :=
  (half_pos (positive _)).trans_le (mesh_bounds (Z.slot p).2).1
theorem mem {d : Bool} {l r : ℚ} {p : Z.Id} :
    p ∈ Z.cells d l r ↔ Z.dir p = d ∧ l ≤ Z.left p ∧ Z.right p ≤ r := by
  simp [cells]

structure Inside (m l r : ℚ) : Prop where
  pos : 0 < m
  keep : Tiny.omitted (level m/8) ≠ Z.a
  rank : Palette.rank Z.a m = Z.g
  low : m/2^55 ≤ l
  high : r ≤ m
  fit : m ≤ Z.R

variable {Z} {m l r : ℚ} {d : Bool} {p : Z.Id}

theorem Inside.find (h : Z.Inside m l r) (d : Bool) (z : ℚ)
    (hz : l+m/2^101 ≤ z) (hu : z < r-m/2^101) :
    ∃ p ∈ Z.cells d l r, Z.left p ≤ z ∧ z < Z.right p := by
  obtain ⟨x,hx,hy⟩ := covering z (by linarith only [h.pos,h.low,hz])
  obtain ⟨hs,he,hw⟩ := mesh_bounds x
  have hh : pow2 x.1 ≤ 2*m := by linarith only [hx,hs,hu,h.high,h.pos]
  have hw' : Saturation.mesh.width x.1 ≤ m/2^101 := by
    have := hw.trans (mul_le_mul_of_nonneg_left hh Saturation.mesh.pos.le)
    change _ ≤ (1/2^450)*(2*m) at this
    linarith only [this,h.pos]
  have hl : l ≤ Saturation.mesh.left x := by
    rw [Grid.right] at hy
    linarith only [hz,hy,hw']
  have hr : Saturation.mesh.right x ≤ r := by
    rw [Grid.right]
    linarith only [hu,hx,hw']
  have hp : (d,x) ∈ Palette.palette Z.R Z.a Z.g := by
    rw [← h.rank]
    refine Palette.listed (p := (d,x)) (r := Z.R) Z.ha h.pos h.keep ?_ hh (hr.trans (h.high.trans h.fit))
    change (1/2^450:ℚ)^2*(2*m)/32 ≤ pow2 x.1
    linarith only [he,hy,hz,h.low,h.pos]
  let p := (Palette.index Z.R Z.a Z.g).symm ⟨(d,x),hp⟩
  have eq : Z.slot p = (d,x) := by simp [slot,p]
  refine ⟨p,(Z.mem).mpr ?_,?_⟩
  · unfold dir left right
    rw [eq]
    exact ⟨rfl,hl,hr⟩
  unfold left right
  rw [eq]
  exact ⟨hx,hy⟩

theorem Inside.total (h : Z.Inside m l r) (d : Bool) :
    r-l-m/2^100 ≤ (Z.cells d l r).sum Z.width := by
  rcases le_total (l+m/2^101) (r-m/2^101) with he|he
  · have h₁ := Trim.Broad.potential_lower (h.find d) he
    have h₂ := Trim.Broad.potential_upper (Z.cells d l r) Z.left Z.right
      (fun p _ => (Z.left_lt p).le) (l+m/2^101) (r-m/2^101)
    have hs := h₁.trans h₂
    simp only [right_eq,add_sub_cancel_left] at hs
    linarith only [hs]
  exact le_trans (by linarith only [he] : r-l-m/2^100 ≤ 0)
    (sum_nonneg (fun _ _ => (Z.width_pos _).le))

theorem Inside.tiny (h : Z.Inside m l r) (hp : p ∈ Z.cells d l r)
    {w : ℚ} (hw : Joint.K*w ≤ m) : w ≤ Cells.delta accuracy * Z.width p := by
  apply le_trans _ (Owner.threshold (Z.slot p).2.1)
  have he : Z.right p ≤ 2*pow2 (Z.slot p).2.1 := (mesh_bounds (Z.slot p).2).2.1
  unfold Joint.K at hw
  linarith only [he,Z.left_lt p,h.low,(Z.mem.mp hp).2.1,hw]

end Rack
end
end SAP.Quantitative.Owner
