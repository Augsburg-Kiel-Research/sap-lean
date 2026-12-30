/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepTabulate

@[expose] public section

/-! The positive sweep runs from the first input rank up to the rank of the radius. All lower slacks are zero. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


theorem scale_band {z : ℚ} (hz : 0 < z) (a : ℕ) :
    level a (Palette.rank a z) ≤ z ∧ z < level a (Palette.rank a z+1) := by
  obtain ⟨h₁,h₂⟩ := Tiny.bounds a (Tiny.level z / 8)
  obtain ⟨hl,hu⟩ := Tiny.bracket hz
  rw [← Tiny.succ] at hu
  rw [Palette.rank,level,level]
  exact ⟨(Tiny.mono.monotone (by omega)).trans hl,hu.trans_le (Tiny.mono.monotone (by omega))⟩

namespace Job
variable (D : Job X m)

def numbers := scalars X D.R ∪ univ.image X.height
def baseRanks := D.numbers.image (Palette.rank D.a)
def top := Palette.rank D.a D.R + 1

omit [LinearOrder ι] in
theorem radius_in : Palette.rank D.a D.R ∈ D.baseRanks :=
  mem_image_of_mem _ (mem_union_left _ (mem_insert_self _ _))

def bottom := D.baseRanks.min' ⟨_,D.radius_in⟩ - 1
def depth := (D.top - (D.bottom+1)).toNat

omit [LinearOrder ι] in
theorem rank_low {z : ℚ} (hz : z ∈ D.numbers) : D.bottom+1 ≤ Palette.rank D.a z := by
  rw [bottom,sub_add_cancel]
  exact min'_le _ _ (mem_image_of_mem _ hz)

omit [LinearOrder ι] in
theorem low : Bottom D D.bottom := by
  have hh {z : ℚ} (hz : z ∈ D.numbers) (hp : 0 < z) :=
    (level_mono D.a (D.rank_low hz)).trans (scale_band hp D.a).1
  exact ⟨fun _ => hh (mem_union_right _ (mem_image_of_mem _ (mem_univ _))) (X.pos _),
    fun _ hz => hh (mem_union_left _ hz)⟩

omit [LinearOrder ι] [Fintype ι] in
theorem upper : D.R < level D.a D.top := by
  rcases D.hr.eq_or_lt with he|he
  · exact he.symm.trans_lt (positive _)
  exact (scale_band he D.a).2

omit [LinearOrder ι] in
theorem span : D.bottom+1 + (D.depth : ℤ) = D.top := by
  have hh := D.rank_low (mem_union_left _ (mem_insert_self D.R _))
  unfold depth top
  omega

def loop (D : Job X m) (g : ℤ) : ℕ → List (Record ι)
  | 0 => []
  | k+1 => tabulate D g (loop D (g+1) k)

theorem loop_ok (g : ℤ) (k : ℕ) : TableOK D g (D.loop g k) := by
  induction k generalizing g with
  | zero => simp [loop,TableOK]
  | succ k ih => exact tabulate_ok (ih (g+1))

def rows := D.loop (D.bottom+1) D.depth

theorem rows_ok : TableOK D (D.bottom+1) D.rows := D.loop_ok _ _

end Job

variable {pay : ℤ → ι → ℚ}

theorem Comparison.loop (h : Comparison D L w pay) (k : ℕ)
    (ht : g+(k : ℤ) = D.top) : CoversRow D L w pay g (D.loop g k) := by
  induction k generalizing g with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at ht
    subst g
    exact CoversRow.base D.upper
  | succ k ih =>
    exact h.tabulate_covers (ih (g := g+1) (by omega))

theorem Comparison.rows (h : Comparison D L w pay) :
    CoversRow D L w pay (D.bottom+1) D.rows := h.loop D.depth D.span

end Scene
end SAP.Quantitative.Saturation
