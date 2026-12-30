/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepTest

@[expose] public section

/-! Every occupied cell is permitted by the same scene. The permission predicate is independent of the comparison packing. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

open Cells
variable {Q} {p : Cell} {i : ι} {a : ℕ} {g : ℤ}

theorem space_eq (Q : View ι) (d : Bool) (A : ι) :
    Q.scene.space Q.X d A = Q.available d A := by
  change (if d = Q.a then Q.room A else Q.r A - Q.room A) = _
  rw [available,room,sub_sub_cancel]

theorem edge_eq (Q : View ι) (j : ι) : (Q.scene.edge j:ℝ) = Q.edge j := by
  change (((1+1/2^146/2)*Q.X.height j:ℚ):ℝ) = _
  push_cast
  rfl

theorem free (hf : Q.Free i p.1 (mesh.left p.2) (mesh.right p.2)) :
    Q.scene.Free Q.X i p := by
  constructor
  · intro A hA hm
    rw [Q.space_eq]
    exact Rat.cast_le.mp (hf.room _ ⟨hA,hm⟩)
  intro ha j hj hm
  rcases hf.clear ha j ⟨hj,hm⟩ with h|h
  · exact .inl (Rat.cast_le.mp h)
  exact .inr (Rat.cast_le.mp ((Q.edge_eq _).trans_le h))

theorem at_level (hi : Q.Near i) (a : ℕ) :
    Q.scene.Group Q.X a (Palette.rank a (Q.scale i)) i := by
  have hp := Rat.cast_pos (K := ℝ) |>.mp (scale_pos hi)
  obtain ⟨h₁,h₂⟩ := Tiny.bounds a (Tiny.level (Q.scale i) / 8)
  obtain ⟨hl,hu⟩ := Tiny.bracket hp
  rw [← Tiny.succ] at hu
  rw [Scene.Group,test hi,test hi,Palette.rank,Scene.level,Scene.level]
  exact ⟨hu.trans_le (Tiny.mono.monotone (by omega)),
    not_lt.mpr ((Tiny.mono.monotone (by omega)).trans hl)⟩

theorem permit (hi : i ∈ Q.levelSet a g) (hf : Q.Free i p.1 (mesh.left p.2) (mesh.right p.2)) :
    Q.scene.Permit Q.X a g i p := by
  obtain ⟨hk,rfl⟩ := mem_filter.mp hi
  have hn : Q.Near i := mem_filter.mp (mem_filter.mp hk).1
  obtain ⟨hs,hp,_⟩ := propsS hn.1
  refine ⟨?_,?_,at_level hn a,free hf⟩
  · intro h
    exact Classes.distinct (mem_filter.mp (mem_filter.mp hp).1).1 (propsH (Q := Q) h).1 rfl
  · intro h
    exact (mem_filter.mp hs).2 (mem_filter.mp (propsF (Q := Q) h).1).2

theorem legal_fraction [Fintype ι] (hr : 2*Q.P.r < Q.X.capacity) (ha : a ∈ range Cutoff.n)
    (g : ℤ) :
    let C := Palette.palette Q.P.r a g
    let atCell := fun c : Fin C.card => (Palette.index Q.P.r a g c).val
    ∃ x, Fractional Q.X (fun d => mesh.width (atCell d).2.1) accuracy x ∧
      fractionalValue Q.X x = weight * Q.X.value (Q.levelSet a g) ∧
      ∀ i d, 0 < x i d → Q.scene.Permit Q.X a g i (atCell d) := by
  intro C atCell
  obtain ⟨x,hx,hv,ho⟩ := Q.assignment hr ha g
  refine ⟨x,hx,?_,fun i d h => permit (ho i d h).1 (ho i d h).2⟩
  refine Eq.trans (sum_congr (rfl : (univ : Finset ι) = univ) (fun i _ => (hv i).symm)) ?_
  rw [← sum_filter]
  rw [show univ.filter (fun i => i ∈ Q.levelSet a g) = Q.levelSet a g by ext; simp]
  exact (mul_sum _ _ _).symm

end View
end
end SAP.Quantitative.Saturation
