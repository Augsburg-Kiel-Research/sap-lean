/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsControllersDraw
public import SAP.CellsTinyBase

@[expose] public section

/-!
# The comparison layout after the two-row deletion

The large-task comparison consists of all tall tasks and the retained
medium rows. Each label controls a fixed set of sides. Shrinking a
medium clearance to the outer band does not affect a neighbor.
-/
namespace SAP.Mixed
open Finset Tiny
open Quantitative.Cutoff (classes pushed row_mem row_near row_flush Retained residual_bounds)
open Quantitative.Rows (Flush width width_attained)
open Menu (tall)

variable {ι : Type} (P : Classes ι) (rows : Answer ι) (y : ι → ℝ)

def owns (d : Bool) (i : ι) := i ∈ P.H ∨ i ∈ rows.tasks ∧ side rows i = d

def measure (i : ι) := if tall P.X P.r i then P.residual i else minimum P rows i

noncomputable def old (d : Bool) (i : ι) := min (P.r:ℝ) (inward P.X y d i)

structure Layout : Prop where
  fits : P.X.Fits P.s y
  radius : 0 ≤ P.r
  narrow : P.r < P.d
  room : 2*P.r < P.X.capacity
  rows_ok : Flush P.X rows
  medium : rows.tasks ⊆ P.M
  short : ∀ i ∈ rows.tasks, P.X.height i ≤ P.X.capacity-2*P.r
  clear : ∀ i ∈ rows.tasks, inward P.X y (side rows i) i ≤ width P.X rows i
  order : ∀ i ∈ rows.tasks, ∀ j ∈ rows.tasks, side rows i = false → side rows j = true →
    P.X.Meet i j → y i + P.X.height i ≤ y j

namespace Layout
variable {P rows y} (h : Layout P rows y) {i j : ι} {d b : Bool}

theorem mem {i : ι} (hi : owns P rows d i) (hs : rows.tasks ⊆ P.M) : i ∈ P.s := by
  rcases hi with h|h
  · exact (Classes.mem_tall h).1
  · exact (Classes.mem_rest (mem_filter.mp (hs h.1)).1).1

include h in
theorem not_tall (hi : i ∈ rows.tasks) : ¬ tall P.X P.r i :=
  (Classes.mem_rest (mem_filter.mp (h.medium hi)).1).2.not_ge

include h in
theorem disjoint (hi : i ∈ rows.tasks) (hj : j ∈ P.H) : ¬ P.X.Meet i j :=
  Classes.medium_separated h.fits h.narrow (h.medium hi) hj

include h in
theorem height (hi : owns P rows d i) : P.r < P.X.height i := by
  rcases hi with h'|h'
  · have hh := (mem_filter.mp h').2
    linarith only [h.room,hh]
  · exact h.narrow.trans_le (mem_filter.mp (h.medium h'.1)).2

include h in
theorem tall_iff (hi : owns P rows d i) : tall P.X P.r i ↔ i ∈ P.H :=
  ⟨fun ht => mem_filter.mpr ⟨mem hi h.medium,ht⟩,fun ht => (mem_filter.mp ht).2⟩

include h in
theorem partner (hi : i ∈ rows.tasks) (hj : owns P rows b j) (hm : P.X.Meet i j) :
    j ∈ rows.tasks ∧ side rows j = b := hj.resolve_left (fun ht => h.disjoint hi ht hm)

include h in
theorem unique (d : Bool) (i j : ι) (hi : owns P rows d i) (hj : owns P rows d j)
    (hm : P.X.Meet i j) : i = j := by
  by_contra hn
  rcases hi with hi|⟨hi,hd⟩ <;> rcases hj with hj|⟨hj,hb⟩
  · exact Classes.tall_separated h.fits h.room hi hj hn hm
  · exact h.disjoint hj hi (P.X.meet_symm hm)
  · exact h.disjoint hi hj hm
  · have he := hd.trans hb.symm
    rcases h.rows_ok.distinct hi hj hn hm with ⟨hl,hu⟩|⟨hl,hu⟩ <;>
      simp [side,hl,hu] at he

include h in
theorem bounds (hi : owns P rows d i) :
    0 ≤ measure P rows i ∧ measure P rows i ≤ P.r := by
  rw [measure]
  split
  next ht =>
    exact ⟨sub_nonneg.mpr (h.fits.height _ (mem hi h.medium)),ht⟩
  next ht =>
    obtain ⟨_,_,he⟩ := width_attained P.X rows i
    exact ⟨le_min h.radius (he ▸ Quantitative.Rows.slack_nonneg h.rows_ok.valid _),min_le_left _ _⟩

include h in
theorem old_bounds (hi : owns P rows d i) :
    0 ≤ old P y d i ∧ old P y d i ≤ measure P rows i := by
  have hm := mem hi h.medium
  have hf := inward_fits h.fits d
  refine ⟨le_min (Rat.cast_nonneg.mpr h.radius) (hf.bottom _ hm),?_⟩
  rw [measure]
  split
  next ht =>
    rw [Classes.residual,Rat.cast_sub]
    exact (min_le_right _ _).trans (le_sub_iff_add_le.mpr (hf.top _ hm))
  next ht =>
    obtain ⟨hr,he⟩ := hi.resolve_left (fun hh => ht ((h.tall_iff hi).mpr hh))
    rw [minimum,Rat.cast_min,← he]
    exact min_le_min le_rfl (h.clear _ hr)

include h in
theorem measured [LinearOrder ι] [Fintype ι] :
    measure P rows i ∈ Menu.slots P.X P.r := by
  rw [measure]
  split
  next => exact Menu.residual_mem _ _
  next =>
    rcases min_choice P.r (width P.X rows i) with h'|h'
    · rw [minimum,h']; exact mem_insert_self _ _
    · rw [minimum,h']
      exact mem_insert_of_mem (Quantitative.Path.Sweep.width_mem
        (fun _ => h.rows_ok.two (filter_subset _ _) (fun _ hk => (mem_filter.mp hk).2)) i)

end Layout

open Quantitative.Cutoff

theorem radius_nonneg (X : Instance ι) (k : ℕ) : 0 ≤ radius X k := by
  have hs : 0 ≤ σ := (Rat.cast_nonneg (K := ℝ)).mp (cast_σ.symm ▸ Quantitative.sigma_pos.le)
  exact mul_nonneg hs (side_pos X k)

theorem layout [LinearOrder ι] (X : Instance ι) (k : ℕ) (s : Finset ι) {y : ι → ℝ}
    (hy : X.Fits s y) (h : Retained X k s) :
    Layout (classes X k s) (pushed X k s y) y := by
  obtain ⟨ha,hb,_⟩ := residual_bounds X k s
  refine ⟨hy,radius_nonneg _ _,ha.trans_lt hb,radius_small _ _,row_flush _ _ _ y hy,
    filter_subset _ _,?_,fun _ hi => clearance X k s hy hi,?_⟩
  · intro i hi
    have hm := (mem_filter.mp hi).1
    rcases sizes X k s h (mem_filter.mp hm).1 with hu|⟨_,hu⟩
    · obtain ⟨p,hsl,_⟩ := trial k X.cap_pos
      have hh : D k * X.capacity ≤ X.height i := (mem_filter.mp hm).2
      exact False.elim ((hu.trans hsl).not_gt (p.narrow.trans_le hh))
    · exact hu.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (ha.trans_lt hb).le
        (by norm_num : (0:ℚ) ≤ 2)) _)
  · intro i hi j hj hi' hj' hm
    have hne : i ≠ j := by rintro rfl; rw [hi'] at hj'; contradiction
    have hn := row_near X k s y hy
    rcases hn.fits.sep i hi j hj hne hm with h₁|h₁
    · exact h₁
    · simp [side,pushed,Quantitative.Rows.push,(hn.opposite hj hi h₁).1] at hj'

end SAP.Mixed
