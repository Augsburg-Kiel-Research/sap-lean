/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepPhysical
public import SAP.CellsSlotOutput

@[expose] public section

/-! Canonical common slots and the scalar and clearance values read from the explicit choices active at a slot. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)

theorem overlap {i j : ι} (h : X.Meet i j) :
    ∃ t : Fin m, Here T i t.val ∧ Here T j t.val := by
  obtain ⟨hl,hu⟩ := (Path.Board.meet_iff T _ _).mpr h
  have hh := max_le (T.length i) hu
  exact ⟨⟨_,hh.trans_lt (T.ends i)⟩,⟨le_max_left _ _,hh⟩,le_max_right _ _,max_le hl (T.length _)⟩

theorem triple {i j k : ι} (h₁ : X.Meet i j) (h₂ : X.Meet j k) (h₃ : X.Meet i k) :
    ∃ t : Fin m, Here T i t.val ∧ Here T j t.val ∧ Here T k t.val := by
  obtain ⟨hi,hj⟩ := (Path.Board.meet_iff T _ _).mpr h₁
  obtain ⟨hj',hk⟩ := (Path.Board.meet_iff T _ _).mpr h₂
  obtain ⟨hi',hk'⟩ := (Path.Board.meet_iff T _ _).mpr h₃
  have hh := max_le (T.length i) (max_le hj hk')
  exact ⟨⟨_,hh.trans_lt (T.ends i)⟩,⟨le_max_left _ _,hh⟩,
    ⟨le_max_of_le_right (le_max_left _ _),max_le hi (max_le (T.length j) hk)⟩,
    le_max_of_le_right (le_max_right _ _),max_le hi' (max_le hj' (T.length k))⟩

variable (L : Scene ι) (R : ℚ)

def TallAt (t : ℕ) (A : ι) := A ∈ L.H ∧ Here T A t
def FloorAt (t : ℕ) (j : ι) := j ∈ L.F ∧ Here T j t
def Paired (t : ℕ) (A j : ι) := L.TallAt T t A ∧ L.FloorAt T t j ∧ L.Pair X A j

def options (t : ℕ) (f : ι → ℚ) : Finset ℚ :=
  insert R (((L.H.filter fun A => Here T A t).image f) ∪
    (((L.H ×ˢ L.F).filter fun z =>
      Here T z.1 t ∧ Here T z.2 t ∧ L.Pair X z.1 z.2).image
      fun z => r X z.1 - X.height z.2))

def least (t : ℕ) (f : ι → ℚ) : ℚ :=
  (L.options T R t f).min' (insert_nonempty _ _)

def slack (t : ℕ) := L.least T R t (r X)
def width (t : ℕ) := L.least T R t L.band

variable {T L R} {A j : ι} {t : ℕ} {f : ι → ℚ}

theorem least_cases (T : Schedule X m) (L : Scene ι) (R : ℚ) (t : ℕ) (f : ι → ℚ) :
    L.least T R t f = R ∨ (∃ A, L.TallAt T t A ∧ f A = L.least T R t f) ∨
    (∃ A j, L.Paired T t A j ∧ r X A - X.height j = L.least T R t f) := by
  have hu : L.least T R t f ∈ L.options T R t f := min'_mem _ _
  rcases mem_insert.mp hu with hu|hu
  · exact .inl hu
  right
  rcases mem_union.mp hu with hu|hu
  · obtain ⟨A,hA,h⟩ := mem_image.mp hu
    exact .inl ⟨A,mem_filter.mp hA,h⟩
  obtain ⟨⟨A,j⟩,hp,h⟩ := mem_image.mp hu
  obtain ⟨hz,hA,hj,hp⟩ := mem_filter.mp hp
  exact .inr ⟨A,j,⟨⟨(mem_product.mp hz).1,hA⟩,⟨(mem_product.mp hz).2,hj⟩,hp⟩,h⟩

theorem least_top (T : Schedule X m) (L : Scene ι) (R : ℚ) (t : ℕ) (f : ι → ℚ) :
    L.least T R t f ≤ R := min'_le _ _ (mem_insert_self _ _)

theorem TallAt.bound (ha : L.TallAt T t A) : L.least T R t f ≤ f A :=
  min'_le _ _ (mem_insert_of_mem (mem_union_left _
    (mem_image_of_mem f (mem_filter.mpr ⟨ha.1,ha.2⟩))))

theorem Paired.bound (hp : L.Paired T t A j) : L.least T R t f ≤ r X A - X.height j :=
  min'_le _ _ (mem_insert_of_mem (mem_union_right _ (mem_image.mpr
    ⟨(A,j),mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1,hp.2.1.1⟩,hp.1.2,hp.2.1.2,hp.2.2⟩,rfl⟩)))

end Scene
end SAP.Quantitative.Saturation
