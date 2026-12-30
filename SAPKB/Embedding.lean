/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.Transfer
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! Give each distinct endpoint its own unit interval on a grid.
The order map is defined on the whole rational line. Only its order
and bounds enter the proof. Neither real exponentials nor the grid
are evaluated by the solver. -/
namespace SAP.Contact.Drawing.KB
open Finset Lax610153.Ranking Lax610153.Regions Lax610153.Definitions
noncomputable section
open scoped Classical

variable (E : Finset ℚ)

def slot (x : ℚ) := (E.filter (· < x)).card

theorem mono {x y : ℚ} (h : x ≤ y) : slot E x ≤ slot E y :=
  card_le_card (fun _ a => mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.trans_le h⟩)

theorem jump {x y : ℚ} (hx : x ∈ E) (h : x < y) : slot E x < slot E y := by
  apply card_lt_card
  refine ⟨fun _ a => mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.trans h⟩,fun s => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (s (mem_filter.mpr ⟨hx,h⟩))).2

def offset (x : ℚ) := 1/(1+Real.exp (-(x:ℝ)))

theorem grow {x y : ℚ} (h : x < y) : offset x < offset y := by
  apply one_div_lt_one_div_of_lt (by positivity)
  exact add_lt_add_right (Real.exp_lt_exp.mpr (neg_lt_neg (Rat.cast_lt.mpr h))) _

def axis : Axis where
  map x := 2*(slot E x : ℝ) + offset x
  strict := fun _ _ h => add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mono E h.le)) (by norm_num)) (grow h)

def segment (s : SAP.Dissection.Span) : Interval ℕ := ⟨2*slot E s.lo,2*slot E s.hi+1⟩

def expand (w : Window) : Box ℕ := ⟨segment E w.x, segment E w.y⟩

theorem positive (w : Window) : proper (expand E w) := by
  constructor
  · have := mono E w.x.valid
    simp only [expand,segment]
    omega
  · have := mono E w.y.valid
    simp only [expand,segment]
    omega

theorem room (x : ℚ) :
    ↑(2*slot E x : ℕ) ≤ (axis E).map x ∧ (axis E).map x ≤ ↑(2*slot E x+1 : ℕ) := by
  have hp : 0 ≤ offset x := by unfold offset; positivity
  have hu : offset x ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+Real.exp (-(x:ℝ)))).mpr
    linarith [Real.exp_pos (-(x:ℝ))]
  simp only [axis,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith

theorem inside_expanded (w : Window) :
    ((axis E).cell w).box ⊆ closed (expand E w) := by
  intro z hz
  exact ⟨⟨(room E _).1.trans hz.1.1,hz.1.2.trans (room E _).2⟩,
    (room E _).1.trans hz.2.1,hz.2.2.trans (room E _).2⟩

theorem separate {v w : Window} (hv : v.ends ⊆ E) (hw : w.ends ⊆ E)
    (dis : ∀ x y, v.on x y → w.on x y → False) :
    separatedBy (· < ·) (expand E v) (expand E w) := by
  have test {x y : ℚ} (hx : x ∈ E) (h : ¬ 2*slot E x+1 < 2*slot E y) : y ≤ x := by
    by_contra! h'
    have := jump E hx h'
    omega
  by_contra h
  simp only [separatedBy,expand,segment,not_or] at h
  have h₁ := test (hv (by simp [Window.ends])) h.1
  have h₂ := test (hw (by simp [Window.ends])) h.2.1
  have h₃ := test (hv (by simp [Window.ends])) h.2.2.1
  have h₄ := test (hw (by simp [Window.ends])) h.2.2.2
  exact dis (max v.x.lo w.x.lo) (max v.y.lo w.y.lo)
    ⟨⟨le_max_left _ _,max_le v.x.valid h₁⟩,le_max_left _ _,max_le v.y.valid h₃⟩
    ⟨⟨le_max_right _ _,max_le h₂ w.x.valid⟩,le_max_right _ _,max_le h₄ w.y.valid⟩

end
end SAP.Contact.Drawing.KB
