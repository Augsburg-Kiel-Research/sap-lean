/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerMesh

@[expose] public section

/-!
Bin exclusion implies separation of intersecting floor tasks. The selection has at most six forbidden colors per task.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

structure Paint where
  a : ℕ
  ok : a ∈ range mesh.N
  flag : ℤ → Prop

def guard (a : ℕ) (u : ℚ) :=
  if 0 < u then mesh.window a ((u:ℝ)*2^25) 5 else ∅

theorem guard_size (a : ℕ) (u : ℚ) : (guard a u).card ≤ 6 := by
  unfold guard
  split
  · exact (mesh.count _).le
  · simp

theorem guard_inside {a : ℕ} {u w : ℚ} (hw : 0 < w)
    (hl : ρ*u ≤ w) (hr : w ≤ u/ρ) : bin a w ∈ guard a u := by
  unfold ρ at hl hr
  have hp : 0 < u := by linarith only [hw,hr]
  rw [guard,ite_eq_left hp]
  apply mesh.inside _ _ (Rat.cast_pos.mpr hw)
  · have hh := Rat.cast_le (K := ℝ) |>.mpr hr
    push_cast at hh
    linarith only [hh]
  · have hh := Rat.cast_le (K := ℝ) |>.mpr hl
    push_cast at hh
    exact le_trans (b := (w:ℝ)*((2:ℝ)^10)^5) (by linarith only [hh])
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) mesh_size.1 5)
        (Rat.cast_nonneg.mpr hw.le))

theorem guard_outside {a : ℕ} {u w : ℚ} (hw : 0 < w)
    (hu : u ≤ 1/2^38*w) : bin a w ∉ guard a u := by
  unfold guard
  split
  next hp =>
    have hh := Rat.cast_le (K := ℝ) |>.mpr hu
    push_cast at hh
    have hg := Rat.cast_pos (K := ℝ) |>.mpr hp
    apply mesh.outside _ _ (Rat.cast_pos.mpr hw) (by positivity)
    exact (mul_le_mul_of_nonneg_left mesh_size.2 (by positivity : 0 ≤ (u:ℝ)*2^25)).trans
      (by linarith only [hh,hg])
  · simp

namespace Data
variable {ι : Type} [DecidableEq ι] (Q : Data ι) (c : Paint)

def selected := Q.floor.filter fun j =>
  c.flag (bin c.a (Q.h j)) ∧ ∀ k ∈ guard c.a (Q.u j), ¬c.flag k

def charged := (Q.side Q.a).filter fun i => c.flag (bin c.a (Q.s i))

def lost (i : ι) := (loPhase (Q.s i) = c.a ∧ c.flag (bin c.a (Q.s i)-1)) ∨
    (hiPhase (Q.s i) = c.a ∧ c.flag (bin c.a (Q.s i)+1))

def border := (Q.side Q.a).filter (Q.lost c)

def easy := (Q.charged c).filter fun i => ¬Q.two (Q.selected c) i

def hard := (Q.charged c).filter fun i => Q.two (Q.selected c) i ∧
  ∀ j, Q.threatens (Q.selected c) i j → bin c.a (Q.h j) = bin c.a (Q.s i)

theorem sub : Q.selected c ⊆ Q.floor := filter_subset _ _

variable {Q c} {i j k : ι} {F : Finset ι}

theorem exclude (hj : j ∈ Q.selected c) (hk : k ∈ Q.selected c) :
    Q.h j < ρ*Q.u k ∨ Q.u k/ρ < Q.h j := by
  by_contra! h
  exact (mem_filter.mp hk).2.2 _ (guard_inside (Q.X.pos j) h.1 h.2) (mem_filter.mp hj).2.1

theorem separate (hj : j ∈ Q.selected c) (hk : k ∈ Q.selected c)
    (hne : j ≠ k) (hm : Q.X.Meet j k) (hl : Q.h j ≤ Q.h k) : Q.h j < ρ*Q.u k := by
  have he := shorter (Q.sub c hj) (Q.sub c hk) hne hm hl
  refine (exclude hj hk).resolve_right (fun h => ?_)
  unfold ρ at h
  linarith only [h,he,Q.X.pos j]

theorem ordinary_gap (hi : i ∈ Q.side Q.a) (hc : i ∉ Q.charged c)
    (hb : i ∉ Q.border c) (hj : j ∈ Q.selected c) :
    Q.h j < (1-8*κ)*Q.s i ∨ (1+8*κ)*Q.s i < Q.h j := by
  by_contra! h
  have hx := (mem_filter.mp hj).2.1
  rcases close_bin c.ok (boundsS (side_in hi)).1 h.1 h.2 with he|he|he
  · exact hc (mem_filter.mpr ⟨hi,he ▸ hx⟩)
  · exact hb (mem_filter.mpr ⟨hi,Or.inl ⟨he.1,he.2 ▸ hx⟩⟩)
  · exact hb (mem_filter.mpr ⟨hi,Or.inr ⟨he.1,he.2 ▸ hx⟩⟩)

end Data
end
end SAP.Quantitative.Owner
