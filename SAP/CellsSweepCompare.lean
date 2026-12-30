/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepSolve
public import SAP.CellsSweepRounded

@[expose] public section

/-! All samples of the saturation comparison admit fixed-label outputs reaching their required profits. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section


namespace View
open Cutoff (radius radius_small)
variable {ι : Type} [DecidableEq ι] [Fintype ι] (Q : View ι)

theorem named {i : ι} (hi : Q.Near i) (R : ℚ) : Q.scale i ∈ Scene.scalars Q.X R := by
  have ht (A : ι) : Q.r A ∈ Scene.scalars Q.X R :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem (Scene.r Q.X) (mem_univ A)))
  have hp (A j : ι) : Q.r A - Q.X.height j ∈ Scene.scalars Q.X R :=
    mem_insert_of_mem (mem_union_right _ (mem_image.mpr
      ⟨(A,j),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩))
  have hh : Q.first i ∈ Scene.scalars Q.X R := by
    rcases first_witness hi with ⟨A,_,e⟩|⟨A,j,_,e⟩
    · exact e ▸ ht A
    exact e ▸ hp A j
  rw [scale]
  rcases le_total (Q.cap i) (Q.block i) with h|h
  · rw [max_eq_right h]
    rcases Q.block_witness i with he|⟨j,hj,e⟩
    · exact he.symm ▸ hh
    obtain ⟨A,_,_,he⟩ := u_witness hj.1.1
    rw [←e,←he]
    exact hp A j
  rw [max_eq_left h]
  rcases Q.cap_witness i with he|⟨A,_,e⟩
  · exact he.symm ▸ hh
  rw [←e]
  rcases Q.v_witness A with he|⟨j,_,_,he⟩
  · exact he.symm ▸ ht A
  exact he ▸ hp A j

theorem included (a : ℕ) (R : ℚ) : Q.levels a ⊆ Scene.ranks Q.X R a := by
  intro g hg
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
  exact mem_image_of_mem _ (Q.named (mem_filter.mp (mem_filter.mp hi).1) R)

theorem regional {a : ℕ} (ha : a ∈ range Cutoff.n) {R : ℚ}
    (he : Q.P.r = R) (hr : 2*R < Q.X.capacity) {m : ℕ}
    (T : Cells.Schedule Q.X m) (g : ℤ) :
    (1-11*accuracy)*(weight*Q.X.value (Q.levelSet a g)) ≤
      Q.X.value (Q.scene.single T hr.le a g).tasks := by
  subst R
  obtain ⟨x,hx,hv,hp⟩ := legal_fraction (Q := Q) hr ha g
  rw [←hv]
  exact Q.scene.single_score T hr.le a g hx hp

variable {k : ℕ} (hr : Q.P.r = radius Q.X k) (hd : Q.P.d = Cutoff.D k*Q.X.capacity)
    (ht : Cutoff.Retained Q.X k Q.P.s)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
include hr hd ht in
theorem solve {a : ℕ} (ha : a ∈ range Cutoff.n) :
    let b := Q.scene.solve Q.X k ids hn all a
    Q.X.Valid b ∧ Q.prize a ≤ Q.X.value b.tasks := by
  have hh := radius_small Q.X k
  have h : Q.scene.Feasible Q.X (radius Q.X k) := hr ▸ Q.feasible (hr.symm ▸ hh)
  obtain ⟨hv,he⟩ := Q.scene.solve_spec Q.X k ids hn all a h
  obtain ⟨b,hb,hb'⟩ := Q.gap hr hd ht ids hn all
  refine ⟨hv,?_⟩
  rw [he,prize]
  refine add_le_add (add_le_add_right (hb'.trans (Q.X.le_best hb)) _) ?_
  rw [←Q.levels_sum a,mul_sum,mul_sum]
  exact le_trans (sum_le_sum fun g _ => Q.regional ha hr hh
    (Cells.Fixed.schedule Q.X ids hn all) g)
    (sum_le_sum_of_subset_of_nonneg (Q.included _ _) (fun _ _ _ => Q.X.value_nonneg _))
end View

end
end SAP.Quantitative.Saturation
