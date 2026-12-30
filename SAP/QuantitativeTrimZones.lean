/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTrimPoints

@[expose] public section

/-!
# Four oriented zones

After removing the bodies strictly crossing either common point,
each remaining body can be assigned a zone and an origin. Measure
the far endpoint of its clipped window from that origin. The result
bounds its height from above and its lifetime minimum from below.
-/
namespace SAP.Quantitative.Trim
open Finset Rows
variable {ι : Type} (X : Instance ι) (a : Answer ι) (y : ι → ℝ) (p q : ℚ)

def Cross (p : ℚ) (i : ι) := y i < p ∧ (p:ℝ) < y i + X.height i

inductive Zone
  | left
  | middleUp
  | middleDown
  | right
  deriving DecidableEq

namespace Zone

def origin : Zone → ℚ
  | left | middleUp => p
  | middleDown | right => q

def forward : Zone → Bool
  | left | middleDown => false
  | middleUp | right => true

def reach (i : ι) : Zone → ℚ
  | left => p - lower X a i
  | middleUp => min q (upper X a i) - p
  | middleDown => q - max p (lower X a i)
  | right => upper X a i - q

def inside (i : ι) : Zone → Prop
  | left => y i + X.height i ≤ p
  | middleUp | middleDown => (p:ℝ) ≤ y i ∧ y i + X.height i ≤ q
  | right => (q:ℝ) ≤ y i

def In (d : Zone) (i : ι) := inside X y p q i d ∧ reach X a p q i d ≤ width X a i

variable {X a y p q} {s : Finset ι} {i : ι} {t : ℚ} {d : Zone}

theorem assign (hpq : p ≤ q) (hp : ¬ Cross X y p i) (hq : ¬ Cross X y q i)
    (hw : Wide X a p i ∨ Wide X a q i) : ∃ d, In X a y p q d i := by
  by_cases h : y i + X.height i ≤ p
  · refine ⟨left,h,?_⟩
    change p - _ ≤ _
    exact hw.elim And.left fun he => (sub_le_sub_right hpq _).trans he.1
  by_cases g : (q:ℝ) ≤ y i
  · refine ⟨right,g,?_⟩
    change _ - q ≤ _
    exact hw.elim (fun he => (sub_le_sub_left hpq _).trans he.2) And.right
  have ha : (p:ℝ) ≤ y i := le_of_not_gt fun h' => hp ⟨h',lt_of_not_ge h⟩
  have hb : y i + X.height i ≤ q := le_of_not_gt fun g' => hq ⟨lt_of_not_ge g,g'⟩
  rcases hw with he | he
  · exact ⟨middleUp,⟨ha,hb⟩,(sub_le_sub_right (min_le_right _ _) _).trans he.2⟩
  · exact ⟨middleDown,⟨ha,hb⟩,(sub_le_sub_left (le_max_right _ _) _).trans he.1⟩

theorem limits (h : In X a y p q d i)
    (hr : (lower X a i:ℝ) ≤ y i ∧ y i + X.height i ≤ upper X a i) :
    let O : ℝ := d.origin p q
    let R : ℝ := reach X a p q i d
    if d.forward then O ≤ y i ∧ y i + X.height i ≤ O + R
    else O-R ≤ y i ∧ y i + X.height i ≤ O := by
  obtain ⟨he,_⟩ := h
  cases d <;> simp only [inside,forward,origin,reach,Rat.cast_sub,Rat.cast_min,
    Rat.cast_max,Bool.false_eq_true,ite_true,ite_false] at he ⊢
  · exact ⟨by linarith only [hr.1],he⟩
  · rw [add_sub_cancel]
    exact ⟨he.1,le_min he.2 hr.2⟩
  · rw [sub_sub_cancel]
    exact ⟨max_le he.1 hr.1,he.2⟩
  · rw [add_sub_cancel]
    exact ⟨he,hr.2⟩

theorem distance (h : In X a y p q d i)
    (hr : (lower X a i:ℝ) ≤ y i ∧ y i + X.height i ≤ upper X a i) :
    0 < reach X a p q i d ∧ reach X a p q i d ≤ width X a i := by
  have hh := limits h hr
  refine ⟨(X.pos i).trans_le (Rat.cast_le (K := ℝ) |>.mp ?_),h.2⟩
  dsimp only at hh
  split at hh <;> linarith only [hh.1,hh.2]

theorem class_height (hy : Windows.InWindows X (lower X a) (upper X a) s y)
    (ht : ∀ i ∈ s, X.Active i t) (h : ∀ i ∈ s, In X a y p q d i) (n : ℤ) :
    ∑ i ∈ part s (fun j => reach X a p q j d) n, X.height i ≤ 2*Tiny.pow2 n := by
  let R (i : ι) := reach X a p q i d
  let u := part s R n
  let O : ℝ := d.origin p q
  let w := 2*Tiny.pow2 n
  have he (i : ι) (hi : i ∈ u) :
      if d.forward then O ≤ y i ∧ y i + X.height i ≤ O + w
      else O-w ≤ y i ∧ y i + X.height i ≤ O := by
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hw := (Tiny.bracket (distance (h i hi) (hy.range i hi)).1).2
    change R i < 2 * Tiny.pow2 (scale R i) at hw
    rw [he] at hw
    have hb : (R i:ℝ) ≤ w := Rat.cast_le.mpr hw.le
    have hv := limits (h i hi) (hy.range i hi)
    dsimp only at hv
    split
    next hd =>
      rw [ite_eq_left hd] at hv
      exact ⟨hv.1,hv.2.trans (add_le_add_right hb _)⟩
    next hd =>
      rw [ite_eq_right hd] at hv
      exact ⟨(sub_le_sub_left hb _).trans hv.1,hv.2⟩
  have hw : 0 ≤ w := mul_nonneg (by norm_num) (Tiny.positive _).le
  by_cases hd : d.forward
  · simp only [hd,ite_true] at he
    exact slot_volume (bottom := O) hy.fits (filter_subset _ _)
      (fun i hi => ht _ (mem_filter.mp hi).1) hw (fun i hi => (he i hi).1) (fun i hi => (he i hi).2)
  · simp only [ite_eq_right hd] at he
    exact slot_volume (bottom := O-w) hy.fits (filter_subset _ _)
      (fun i hi => ht _ (mem_filter.mp hi).1) hw (fun i hi => (he i hi).1)
      (fun i hi => (he i hi).2.trans_eq (sub_add_cancel _ _).symm)

end Zone
end SAP.Quantitative.Trim
