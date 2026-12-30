/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsShort
public import SAP.CellsBundlesMarks

@[expose] public section

/-!
# Inward address transformation for the position comparison

Each selected dyadic scale gets an expansion interval. The map is the
maximum of a contracted baseline and a family of piecewise linear tents.
Only rational cell endpoints need to be evaluated. On a selected
interval the corresponding tent is maximal, so its slope is exact.
-/
namespace SAP.Position
open Finset
open Quantitative.Cutoff (e n)

structure Ramp where
  α : ℚ
  pos : 0 < α
  upper : α ≤ 1
  scales : Finset ℚ
  positive : ∀ p ∈ scales, 0 < p
  apart : ∀ p ∈ scales, ∀ q ∈ scales, p < q → 4*p ≤ α*q/2

namespace Ramp
variable (R : Ramp)

def slope := e*R.α/32
def rise (p x : ℚ) := (1+R.slope)*x - (e+R.slope)*(R.α*p/2)
def tent (p x : ℚ) := min (R.rise p x) ((1-3*e)*x + 6*e*p)
def menu (x : ℚ) := insert ((1-e)*x) (R.scales.image fun p => R.tent p x)
def bend (x : ℚ) := (R.menu x).max' (insert_nonempty _ _)

theorem epos : 0 < e := by norm_num [e,n]

theorem slope_pos : 0 < R.slope :=
  div_pos (mul_pos epos R.pos) (by norm_num)

theorem slope_le : R.slope ≤ e := by
  unfold slope
  linarith only [mul_le_mul_of_nonneg_left R.upper epos.le,epos]

theorem base (x : ℚ) : (1-e)*x ≤ R.bend x :=
  le_max' (R.menu x) _ (mem_insert_self _ _)

theorem above (p x : ℚ) (hp : p ∈ R.scales) : R.tent p x ≤ R.bend x :=
  le_max' (R.menu x) _ (mem_insert_of_mem (mem_image_of_mem _ hp))

theorem cases (x : ℚ) :
    R.bend x = (1-e)*x ∨ ∃ p ∈ R.scales, R.bend x = R.tent p x := by
  rcases mem_insert.mp (max'_mem (R.menu x) (insert_nonempty _ _)) with h | h
  · exact .inl h
  · obtain ⟨p,hp,he⟩ := mem_image.mp h
    exact .inr ⟨p,hp,he.symm⟩

theorem increase {x y : ℚ} (h : x ≤ y) :
    (1-3*e)*(y-x) ≤ R.bend y - R.bend x := by
  rcases R.cases x with he|⟨p,hp,he⟩
  · rw [he]
    linarith only [R.base y,mul_nonneg epos.le (sub_nonneg.mpr h)]
  · have hl : (1-3*e)*(y-x) + R.tent p x ≤ R.tent p y := by
      unfold tent
      apply le_min
      · have hv := min_le_left (R.rise p x) ((1-3*e)*x+6*e*p)
        unfold rise at *
        linarith only [hv,mul_nonneg (add_nonneg R.slope_pos.le
          (mul_nonneg (by norm_num : (0:ℚ) ≤ 3) epos.le)) (sub_nonneg.mpr h)]
      · linarith only [min_le_right (R.rise p x) ((1-3*e)*x+6*e*p)]
    rw [he]
    exact le_sub_iff_add_le.mpr (hl.trans (R.above p y hp))

theorem mono : StrictMono R.bend := by
  intro x y h
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (by norm_num [e,n] : 0 < 1-3*e) (sub_pos.mpr h))
    (R.increase h.le))

theorem low {p x : ℚ} (h : x ≤ R.α*p/2) : R.tent p x ≤ (1-e)*x := by
  apply (min_le_left _ _).trans
  unfold rise
  linarith only [mul_le_mul_of_nonneg_left h (add_nonneg epos.le R.slope_pos.le)]

theorem high {p x : ℚ} (h : 3*p ≤ x) : R.tent p x ≤ (1-e)*x := by
  apply (min_le_right _ _).trans
  linarith only [mul_le_mul_of_nonneg_left h epos.le]

theorem ceiling {x : ℚ} (hx : 0 ≤ x) : R.bend x ≤ x := by
  have hb : (1-e)*x ≤ x := by linarith only [mul_nonneg epos.le hx]
  rcases R.cases x with he|⟨p,hp,he⟩
  · exact he.trans_le hb
  rw [he]
  rcases le_total (3*p) x with h|h
  · exact (R.high h).trans hb
  apply (min_le_left _ _).trans
  have he := R.positive p hp
  have ha := mul_nonneg R.pos.le he.le
  unfold rise
  linarith only [mul_le_mul_of_nonneg_left h R.slope_pos.le,
    mul_nonneg epos.le ha,mul_nonneg R.slope_pos.le ha,
    congrArg (· * p) (show R.slope = e*R.α/32 from rfl)]

theorem nonneg {x : ℚ} (hx : 0 ≤ x) : 0 ≤ R.bend x :=
  (mul_nonneg (by norm_num [e,n] : 0 ≤ 1-e) hx).trans (R.base x)

theorem on_scale {p x : ℚ} (hp : p ∈ R.scales) (hl : R.α*p/2 ≤ x) (hu : x ≤ 2*p) :
    R.bend x = R.rise p x := by
  have hn := R.positive p hp
  have hb : (1-e)*x ≤ R.rise p x := by
    unfold rise
    linarith only [mul_le_mul_of_nonneg_left hl (add_nonneg epos.le R.slope_pos.le)]
  have he : R.tent p x = R.rise p x := by
    unfold tent
    apply min_eq_left
    unfold rise
    linarith only [mul_le_mul_of_nonneg_left hu R.slope_pos.le,
      mul_le_mul_of_nonneg_left hu epos.le,mul_nonneg epos.le (mul_nonneg R.pos.le hn.le),
      mul_nonneg R.slope_pos.le (mul_nonneg R.pos.le hn.le),
      congrArg (· * p) (show R.slope = e*R.α/32 from rfl)]
  refine le_antisymm ?_ (he.symm.trans_le (R.above p x hp))
  rcases R.cases x with h|⟨q,hq,h⟩
  · exact h.trans_le hb
  rw [h]
  rcases lt_trichotomy q p with h|h|h
  · exact (R.high (by linarith only [R.apart q hq p hp h,hl,R.positive q hq])).trans hb
  · exact h ▸ he.le
  · exact (R.low (by linarith only [R.apart p hp q hq h,hu,hn])).trans hb

theorem expansion {p x y : ℚ} (hp : p ∈ R.scales)
    (hl : R.α*p/2 ≤ x) (hm : x ≤ y) (hu : y ≤ 2*p) :
    R.bend y - R.bend x = (1+R.slope)*(y-x) := by
  rw [R.on_scale hp (hl.trans hm) hu,R.on_scale hp hl (hm.trans hu),rise,rise]
  ring

end Ramp
end SAP.Position
