/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsPalette

@[expose] public section

/-! One shift retains the desired share of all near names. Their per-palette fractions are simultaneous. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

open Cutoff (n e)
open Cells

def near := Q.S.filter fun i => (Q.live i).Nonempty
def transfer := Q.S.filter fun i => ¬(Q.live i).Nonempty
def keep (a : ℕ) := Q.near.filter fun i => omitted (level (Q.scale i) / 8) ≠ a
def levelSet (a : ℕ) (g : ℤ) := (Q.keep a).filter fun i => Palette.rank a (Q.scale i) = g

theorem partition : Q.X.value Q.near + Q.X.value Q.transfer = Q.X.value Q.S :=
  sum_filter_add_sum_filter_not _ _ _

theorem shifted : ∃ a ∈ range n, (1-e)*Q.X.value Q.near ≤ Q.X.value (Q.keep a) := by
  let lost (a : ℕ) := ∑ i ∈ Q.near,
    if omitted (level (Q.scale i) / 8) = a then Q.X.profit i else 0
  have avg : ∑ a ∈ range n, lost a ≤ ∑ _a ∈ range n, e*Q.X.value Q.near := by
    unfold lost
    rw [sum_comm,sum_const,card_range,nsmul_eq_mul,←mul_assoc,
      show (n:ℚ)*e = 1 from Tiny.trial.unit,one_mul]
    exact le_of_eq (sum_congr rfl fun i _ => sum_ite_eq_of_mem _ _ _ (omitted_mem _))
  obtain ⟨a,ha,hl⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr shifts_pos.ne') avg
  have he : lost a + Q.X.value (Q.keep a) = Q.X.value Q.near := by
    unfold lost keep Instance.value
    rw [← sum_filter]
    exact sum_filter_add_sum_filter_not _ _ _
  exact ⟨a,ha,by linarith⟩

def levels (a : ℕ) := (Q.keep a).image (fun i => Palette.rank a (Q.scale i))

theorem levels_sum (a : ℕ) :
    ∑ g ∈ Q.levels a, Q.X.value (Q.levelSet a g) = Q.X.value (Q.keep a) := by
  simp only [levelSet,Instance.value,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => sum_ite_eq_of_mem _ _ _ (mem_image_of_mem _ hi)

theorem assignment [Fintype ι] (hr : 2*Q.P.r < Q.X.capacity) {a : ℕ} (ha : a ∈ range n)
    (g : ℤ) :
    let C := Palette.palette Q.P.r a g
    let atCell := fun c : Fin C.card => (Palette.index Q.P.r a g c).val
    ∃ x, Fractional Q.X (fun d => mesh.width (atCell d).2.1) accuracy x ∧
      (∀ i, (if i ∈ Q.levelSet a g then weight*Q.X.profit i else 0) = ∑ c, Q.X.profit i*x i c) ∧
      ∀ i d, 0 < x i d → i ∈ Q.levelSet a g ∧
        Q.Free i (atCell d).1 (mesh.left (atCell d).2) (mesh.right (atCell d).2) := by
  intro C atCell
  apply assign atCell
  intro i hi
  obtain ⟨hk,he⟩ := mem_filter.mp hi
  obtain ⟨hn,ho⟩ := mem_filter.mp hk
  have hh : Q.Near i := mem_filter.mp hn
  obtain ⟨p,hp⟩ := locate hr hh
  have hpp : p ∈ C := by
    unfold C
    rw [←he]
    exact Palette.listed ha (Rat.cast_pos (K := ℝ) |>.mp (scale_pos hh)) ho
      hp.band.1 hp.band.2 hp.inRange
  obtain ⟨d,hd⟩ := (Palette.index Q.P.r a g).surjective ⟨p,hpp⟩
  have e : atCell d = p := congrArg Subtype.val hd
  exact ⟨d,e.symm ▸ hp,hi,by rw [e]; exact hp.free⟩

end View
end
end SAP.Quantitative.Saturation
