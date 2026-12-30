/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerSoundness

@[expose] public section

/-! # Local placements in an open cell and a blocked run

The two halves of a blocked run may each hold at most `D-1` incoming
cell tasks. Use a uniform pitch of `1+nδ` within each half. The early
selector occupies the upper half after the H tasks expire, and the late
selector occupies the lower half after the replacements expire.
-/

namespace SAP.Lower.Gadget
open Finset
variable {n m P : ℕ} (G : Gadget n m P) {j l : Job n m P} {x y : ℚ}

def overlap (j l : Job n m P) : Prop := start j < G.stop l ∧ start l < G.stop j

def separate (j l : Job n m P) (x y : ℚ) : Prop :=
  x+G.height j ≤ y ∨ y+G.height l ≤ x

theorem overlap.symm (h : G.overlap j l) : G.overlap l j := And.symm h

theorem separate.symm (h : G.separate j l x y) : G.separate l j y x := Or.symm h

theorem separate.shift {z : ℚ} (h : G.separate j l x y) : G.separate j l (z+x) (z+y) := by
  unfold separate at *
  rcases h with h | h
  · left; linarith
  · right; linarith

theorem cell_bounds (i : Fin n) :
    0 < initial n (label i) ∧ initial n (label i) ≤ initial n n ∧
    replacement n G.rank (label i) ≤ initial n (label i) ∧
    replacement n G.rank (label i)+payHeight n (G.rank (label i)) = 2*initial n (label i) := by
  obtain ⟨_,_,hz,_,hd,_⟩ := widths G.positive
  have hh : initial n (label i) ≤ initial n n := by
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (show (label i : ℚ) ≤ n by exact_mod_cast i.isLt) hd.le) _
  refine ⟨G.widths_positive (.g i),hh,?_,sub_add_cancel _ _⟩
  have he : initial n n ≤ payHeight n (G.rank (label i)) := by
    unfold initial payHeight base
    linarith [show 0 ≤ (n : ℚ)*delta n by positivity,
      show 0 ≤ (G.rank (label i) : ℚ)*zeta n by positivity]
  unfold replacement
  linarith

inductive OpenCell (i : Fin n) (win : Fin m × Fin 3) : Job n m P → ℚ → Prop where
  | g : OpenCell i win (.g i) 0
  | h : OpenCell i win (.h i) (initial n (label i))
  | a : OpenCell i win (.a i) 0
  | reward (hr : G.rank (label i) = label win.1) :
      OpenCell i win (.reward win.1 win.2) (replacement n G.rank (label i))

theorem open_bounds {i : Fin n} {win : Fin m × Fin 3} (hc : G.OpenCell i win j x) :
    0 ≤ x ∧ x+G.height j ≤ 2*initial n (label i) := by
  obtain ⟨hp,_,ha,he⟩ := G.cell_bounds i
  cases hc with
  | reward hr =>
      refine ⟨(G.widths_positive (.a i)).le,?_⟩
      rw [hr] at he
      exact he.le
  | _ => simp only [height]; unfold label at *; constructor <;> linarith

theorem open_separate {i : Fin n} {win : Fin m × Fin 3}
    (hj : G.OpenCell i win j x) (hl : G.OpenCell i win l y)
    (hne : j ≠ l) (ht : G.overlap j l) : G.separate j l x y := by
  have ha := (G.cell_bounds i).2.2.1
  cases hj <;> cases hl <;>
    simp only [overlap,start,stop] at ht <;>
    simp only [separate,height,label,zero_add] <;> try first | contradiction | tauto | omega
  all_goals unfold label at *
  all_goals first | omega | (left;linarith)

def pitch (n : ℕ) := initial n n

theorem pitch_room : ((G.D : ℚ)-1)*pitch n < G.D := by
  obtain ⟨_,_,_,_,hd,he⟩ := widths G.positive
  have hu := mul_le_mul_of_nonneg_right (show (G.D : ℚ) ≤ n by exact_mod_cast G.sizes.2.1)
    (show 0 ≤ (n : ℚ)*delta n by positivity)
  unfold pitch initial
  linarith [show 0 ≤ (n : ℚ)*delta n by positivity]

def offset (n src : ℕ) (i : Fin n) : ℚ := ((i.val : ℚ)-src)*pitch n

theorem offset_room {src : ℕ} {i : Fin n} (hi : src ≤ i.val) (hi' : i.val+1 < src+G.D) :
    0 ≤ offset n src i ∧ offset n src i+pitch n ≤ G.D := by
  have hp := (widths G.positive).2.2.2.2.1
  have h₁ : (src : ℚ) ≤ i.val := by exact_mod_cast hi
  have h₂ : (i.val : ℚ)+1+1 ≤ src+G.D := by exact_mod_cast hi'
  have h₃ : 0 ≤ pitch n := by unfold pitch initial; positivity
  unfold offset
  exact ⟨mul_nonneg (sub_nonneg.mpr h₁) h₃,by
    linarith [G.pitch_room,mul_le_mul_of_nonneg_right h₂ h₃]⟩

theorem offset_step {i k : Fin n} (src : ℕ) (hi : i.val < k.val) :
    offset n src i+pitch n ≤ offset n src k := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hp := (widths hn).2.2.2.2.1
  have h : (i.val : ℚ)+1 ≤ k.val := by exact_mod_cast hi
  have h₃ : 0 ≤ pitch n := by unfold pitch initial; positivity
  unfold offset
  linarith [mul_le_mul_of_nonneg_right h h₃]

inductive Run (src : ℕ) (k : Fin P) : Job n m P → ℚ → Prop where
  | g (i : Fin n) (hi : src ≤ i.val) (hi' : i.val+1 < src+G.D) :
      Run src k (.g i) (offset n src i)
  | a (i : Fin n) (hi : src ≤ i.val) (hi' : i.val+1 < src+G.D) :
      Run src k (.a i) (offset n src i)
  | h (i : Fin n) (hi : src ≤ i.val) (hi' : i.val+1 < src+G.D) :
      Run src k (.h i) (G.D+offset n src i)
  | early : Run src k (.early k) G.D
  | late : Run src k (.late k) 0

theorem run_bounds {src : ℕ} {k : Fin P} (h : G.Run src k j x) :
    0 ≤ x ∧ x+G.height j ≤ 2*G.D := by
  have hd : (0 : ℚ) ≤ G.D := by positivity
  cases h with
  | g i hi hi' | a i hi hi' | h i hi hi' =>
      obtain ⟨h₁,h₂⟩ := G.offset_room hi hi'
      obtain ⟨_,h₃,h₄,_⟩ := G.cell_bounds i
      unfold pitch at h₂
      unfold label at h₃ h₄
      simp only [height]
      constructor <;> linarith
  | early | late => simp only [height]; constructor <;> linarith

theorem same_row {i i' : Fin n} {src : ℕ} (hne : i ≠ i')
    (hj : G.height j ≤ pitch n) (hl : G.height l ≤ pitch n) :
    G.separate j l (offset n src i) (offset n src i') := by
  rcases lt_or_gt_of_ne (show i.val ≠ i'.val from fun he => hne (Fin.ext he)) with hu|hu
  · exact Or.inl ((add_le_add_right hj _).trans (offset_step src hu))
  · exact Or.inr ((add_le_add_right hl _).trans (offset_step src hu))

theorem halves {i i' : Fin n} {src : ℕ}
    (hi : src ≤ i.val) (hi' : i.val+1 < src+G.D) (hk : src ≤ i'.val) (hk' : i'.val+1 < src+G.D)
    (hj : G.height j ≤ pitch n) :
    G.separate j l (offset n src i) (G.D+offset n src i') := by
  exact Or.inl (((add_le_add_right hj _).trans (G.offset_room hi hi').2).trans
    (le_add_of_nonneg_right (G.offset_room hk hk').1))

theorem run_separate {src : ℕ} {k : Fin P}
    (hj : G.Run src k j x) (hl : G.Run src k l y)
    (hne : j ≠ l) (ht : G.overlap j l) : G.separate j l x y := by
  have hg (i : Fin n) : G.height (.g i) ≤ pitch n := (G.cell_bounds i).2.1
  have hh (i : Fin n) : G.height (.h i) ≤ pitch n := (G.cell_bounds i).2.1
  have ha (i : Fin n) : G.height (.a i) ≤ pitch n :=
    (G.cell_bounds i).2.2.1.trans (G.cell_bounds i).2.1
  have hlast (i : Fin n) := G.last (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
  cases hj <;> cases hl
  case g.g i _ _ i' _ _ => exact G.same_row (fun he => hne (by rw [he])) (hg i) (hg i')
  case a.a i _ _ i' _ _ => exact G.same_row (fun he => hne (by rw [he])) (ha i) (ha i')
  case h.h i _ _ i' _ _ => exact separate.shift G (G.same_row (fun he => hne (by rw [he])) (hh i) (hh i'))
  case g.a i _ _ i' _ _ =>
    exact G.same_row (by rintro rfl; exact (lt_irrefl _ ht.2)) (hg i) (ha i')
  case a.g i _ _ i' _ _ =>
    exact G.same_row (by rintro rfl; exact (lt_irrefl _ ht.1)) (ha i) (hg i')
  case g.h i u v _ w z => exact G.halves u v w z (hg i)
  case a.h i u v _ w z => exact G.halves u v w z (ha i)
  case h.g _ u v i w z => exact separate.symm G (G.halves w z u v (hg i))
  case h.a _ u v i w z => exact separate.symm G (G.halves w z u v (ha i))
  case g.early i u v => exact Or.inl ((add_le_add_right (hg i) _).trans (G.offset_room u v).2)
  case a.early i u v => exact Or.inl ((add_le_add_right (ha i) _).trans (G.offset_room u v).2)
  case early.g i u v => exact Or.inr ((add_le_add_right (hg i) _).trans (G.offset_room u v).2)
  case early.a i u v => exact Or.inr ((add_le_add_right (ha i) _).trans (G.offset_room u v).2)
  case early.late => exact Or.inr (by simp [height])
  case late.early => exact Or.inl (by simp [height])
  case h.early i _ _ | early.h i _ _ | late.h i _ _ | h.late i _ _ =>
    have := hlast i
    simp only [overlap,start,stop] at ht
    omega
  all_goals first | contradiction | (simp only [overlap,start,stop] at ht; omega)

end SAP.Lower.Gadget
