/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerThreat

@[expose] public section

/-!
A finite mesh replaces the continuous random logarithmic shift. At most two phases can incur a loss at a fixed residual.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation (Mesh)

def mesh : Mesh := ⟨1+1/2^16,2^19,by norm_num,by decide⟩
theorem mesh_q : mesh.q = 1+1/2^16 := rfl
theorem mesh_n : mesh.N = 2^19 := rfl

theorem mesh_size : (2:ℝ)^10 ≤ mesh.V ∧ mesh.V ≤ 2^12 := by
  let m := (2:ℕ)^11
  have h : (33/32:ℝ) ≤ mesh.q^m := by
    refine le_trans ?_ (one_add_mul_le_pow (a := 1/2^16) (by norm_num) m)
    norm_num [m]
  have h' : (31/32:ℝ) ≤ (1-1/2^16)^m := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (a := -(1/2^16)) (by norm_num) m)
    norm_num [m]
  have h'' : (31/32:ℝ)*mesh.q^m ≤ 1 := by
    have q : (1-1/2^16)*mesh.q ≤ 1 := by rw [mesh_q]; norm_num
    have v := pow_le_pow_left₀ (mul_nonneg (by norm_num) mesh.qp.le) q m
    rw [mul_pow,one_pow] at v
    exact (mul_le_mul_of_nonneg_right h' (pow_pos mesh.qp m).le).trans v
  have hu : mesh.q^m ≤ 32/31 := by linarith only [h'']
  rw [Mesh.V,show mesh.N = m*256 by decide,pow_mul]
  exact ⟨(by norm_num : (2:ℝ)^10 ≤ (33/32)^256).trans
    (pow_le_pow_left₀ (by norm_num) h _),
    (pow_le_pow_left₀ (pow_pos mesh.qp _).le hu 256).trans (by norm_num)⟩

def bin (a : ℕ) (u : ℚ) := mesh.bin a (u:ℝ)
def loPhase (u : ℚ) := mesh.phase (mesh.rank (u:ℝ))
def hiPhase (u : ℚ) := mesh.phase (mesh.rank (u:ℝ)+1)
def Inner (a : ℕ) (u : ℚ) := loPhase u ≠ a ∧ hiPhase u ≠ a

variable {a : ℕ} {u w : ℚ}

theorem close_bin (ha : a ∈ range mesh.N) (hu : 0 < u) (hl : (1-8*κ)*u ≤ w)
    (hr : w ≤ (1+8*κ)*u) :
    bin a w = bin a u ∨ loPhase u = a ∧ bin a w = bin a u - 1 ∨
      hiPhase u = a ∧ bin a w = bin a u + 1 := by
  have hp := Rat.cast_pos (K := ℝ) |>.mpr hu
  have hh := Rat.cast_le (K := ℝ) |>.mpr hl
  have hh' := Rat.cast_le (K := ℝ) |>.mpr hr
  unfold κ at hh hh'
  push_cast at hh hh'
  have hw : 0 < (w:ℝ) := by linarith only [hh,hp]
  have h₁ : (u:ℝ) ≤ mesh.q*(w:ℝ) := by rw [mesh_q]; linarith only [hh,hp]
  have h₂ : (w:ℝ) ≤ mesh.q*(u:ℝ) := by rw [mesh_q]; linarith only [hh',hp]
  have aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ mesh.q*y) :
      mesh.rank x ≤ mesh.rank y + 1 := by
    have he := (mesh.at_rank hx).1.trans_lt (h.trans_lt
      (mul_lt_mul_of_pos_left (mesh.at_rank hy).2 mesh.qp))
    rw [mul_comm,← zpow_add_one₀ mesh.qp.ne'] at he
    have hf := (zpow_right_strictMono₀ mesh.q1).lt_iff_lt.mp he
    omega
  have hL := aux hp hw h₁
  have hR := aux hw hp h₂
  have ph (k : ℤ) : mesh.phase (mesh.edge a k) = a := by
    rw [Mesh.phase,Mesh.edge,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega)
      (by have := mem_range.mp ha; omega),Int.toNat_natCast]
  obtain ⟨hl₁,hl₂⟩ := mesh.edge_le (a := a) (x := u)
  obtain ⟨hr₁,hr₂⟩ := mesh.edge_le (a := a) (x := w)
  unfold bin loPhase hiPhase
  have hx := mem_range.mp ha
  have hs : mesh.edge a (mesh.bin a (u:ℝ)) ≤ mesh.rank (w:ℝ)+1 := by omega
  have ht : mesh.rank (w:ℝ) ≤ mesh.edge a (mesh.bin a (u:ℝ)+1) := by omega
  rcases lt_trichotomy (mesh.bin a (w:ℝ)) (mesh.bin a (u:ℝ)) with h|h|h
  · have he := ph (mesh.bin a (u:ℝ))
    unfold Mesh.edge at *
    rw [mesh_n] at *
    refine .inr (.inl ⟨?_,by omega⟩)
    convert he using 2
    omega
  · exact .inl h
  · have he := ph (mesh.bin a (u:ℝ)+1)
    unfold Mesh.edge at *
    rw [mesh_n] at *
    refine .inr (.inr ⟨?_,by omega⟩)
    convert he using 2
    omega

theorem same_bin (ha : a ∈ range mesh.N) (hu : 0 < u) (h : Inner a u)
    (hl : (1-8*κ)*u ≤ w) (hr : w ≤ (1+8*κ)*u) : bin a w = bin a u :=
  (close_bin ha hu hl hr).resolve_right (fun hc =>
    hc.elim (fun h' => h.1 h'.1) (fun h' => h.2 h'.1))

theorem thick (a : ℕ) (hu : 0 < u) (hw : 0 < w) (h : bin a w = bin a u) :
    u ≤ 2^12*w := by
  obtain ⟨_,hr⟩ := mesh.bracket a (Rat.cast_pos (K := ℝ) |>.mpr hu)
  obtain ⟨hl,_⟩ := mesh.bracket a (Rat.cast_pos (K := ℝ) |>.mpr hw)
  unfold Mesh.base at hl hr
  unfold bin at h
  rw [h] at hl
  apply Rat.cast_le (K := ℝ) |>.mp
  rw [mul_comm]
  push_cast
  exact hr.le.trans (mul_le_mul hl mesh_size.2 (zero_lt_one.trans mesh.large).le
    (Rat.cast_nonneg.mpr hw.le))

end
end SAP.Quantitative.Owner
