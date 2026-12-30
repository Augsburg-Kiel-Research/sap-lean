/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeShiftScore
public import SAP.Dyadic
public import SAP.CellsFixedPath

@[expose] public section

/-!
# Disjoint ceiling cells for one-sided recovery

All widths use the original rows. The new placement only enters the
eligibility test for a cell. A task may belong to exactly one dyadic
class. The cell solver therefore uses one cell at a time.
-/
namespace SAP.Quantitative.Rows.Bands
open Finset Tiny Cells

variable {ι : Type} (X : Instance ι) (rows : Answer ι)

def bucket (i : ι) := level (width X rows i)

def lo (n : ℤ) := X.capacity - pow2 n

def size (n : ℤ) := pow2 n / 2

def ε : ℚ := 1/2^9

theorem small_cut : 4/(2^300 : ℚ) ≤ Cells.delta (ε/32) := by
  rw [delta_eq,show 300 = 150*2 by rfl,pow_mul]
  norm_num [ε]

theorem width_upper (i : ι) : width X rows i ≤ X.capacity := by
  apply (width_slack X rows i _ (X.active_start i)).trans
  exact sub_le_self _ (sum_nonneg fun j _ => (X.pos j).le)

theorem sep {n m : ℤ} (h : n < m) : lo X m + size m ≤ lo X n := by
  have hh := Tiny.mono.monotone (show n+1 ≤ m by omega)
  rw [Tiny.succ] at hh
  unfold lo size
  linarith only [hh]

theorem ceiling (n : ℤ) : lo X n + size n ≤ X.capacity := by
  unfold lo size
  linarith only [Tiny.positive n]

def levels [Fintype ι] := (univ.filter (fun i => 0 < width X rows i)).image (bucket X rows)

theorem levels_card [Fintype ι] : (levels X rows).card ≤ Fintype.card ι :=
  card_image_le.trans (card_le_univ _)

theorem floor [Fintype ι] {n : ℤ} (hn : n ∈ levels X rows) : 0 ≤ lo X n := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  exact sub_nonneg.mpr ((bracket (mem_filter.mp hi).2).1.trans (width_upper X rows i))

structure Spread (s : Finset ι) : Prop where
  small : ∀ i ∈ s, X.height i ≤ width X rows i / 2^300
  load : ∀ t z, 0 < z →
    ∑ i ∈ s.filter (fun i => X.Active i t ∧ width X rows i ≤ z), X.height i ≤ z/4

variable {X rows} {s s' : Finset ι} {i : ι} {n : ℤ}

theorem Spread.restrict (h : Spread X rows s) (hs : s' ⊆ s) : Spread X rows s' :=
  ⟨fun i hi => h.small i (hs hi), fun t z hz =>
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
      (fun j _ _ => (X.pos j).le)).trans (h.load t z hz)⟩

theorem Spread.pos (h : Spread X rows s) (hi : i ∈ s) : 0 < width X rows i := by
  have hh := (X.pos i).trans_le (h.small i hi)
  exact (div_pos_iff_of_pos_right (by positivity : 0 < (2:ℚ)^300)).mp hh

set_option exponentiation.threshold 320 in
theorem Spread.tiny (h : Spread X rows s) (hi : i ∈ s) (he : bucket X rows i = n) :
    X.height i ≤ Cells.delta (ε/32) * size n := by
  subst n
  have hh : width X rows i < 2*pow2 (bucket X rows i) := (bracket (h.pos hi)).2
  have hp := mul_le_mul_of_nonneg_right small_cut (Tiny.positive (bucket X rows i)).le
  calc
    X.height i ≤ width X rows i / 2^300 := h.small i hi
    _ ≤ (2*pow2 (bucket X rows i)) / 2^300 :=
      div_le_div_of_nonneg_right hh.le (by positivity)
    _ = 4/2^300 * pow2 (bucket X rows i) / 2 := by ring
    _ ≤ _ := by unfold size; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hp (by norm_num)

theorem Spread.fills (h : Spread X rows s) (n : ℤ) (t : ℚ) :
    ∑ i ∈ s.filter (fun i => bucket X rows i = n ∧ X.Active i t), X.height i ≤ size n := by
  have hs : s.filter (fun i => bucket X rows i = n ∧ X.Active i t) ⊆
      s.filter (fun i => X.Active i t ∧ width X rows i ≤ 2*pow2 n) := by
    intro i hi
    obtain ⟨hi',he,ha⟩ := mem_filter.mp hi
    subst n
    exact mem_filter.mpr ⟨hi',ha,(bracket (h.pos hi')).2.le⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => (X.pos j).le)).trans
  have hu := h.load t (2*pow2 n) (mul_pos (by norm_num) (Tiny.positive n))
  unfold size
  linarith only [hu]

end SAP.Quantitative.Rows.Bands
