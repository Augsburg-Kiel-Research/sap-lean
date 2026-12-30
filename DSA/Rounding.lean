/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Scale
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Geometric classes and integer heights

The lower bound on a nominal height is l. In each of m steps per
binary order of magnitude the threshold grows by 1+1/m. The final
rounding to multiples of l/m costs at most another 1/m.
-/

namespace DSA.Rounding

def ratio (m : ℕ) : ℚ := 1 + 1 / (m : ℚ)
def loss (m : ℕ) : ℚ := 1 + 2 / (m : ℚ)

theorem ratio_ge (m : ℕ) : 1 ≤ ratio m := le_add_of_nonneg_right (by positivity)

theorem loss_ge (m : ℕ) : 1 ≤ loss m := le_add_of_nonneg_right (by positivity)

theorem doubles {m : ℕ} (hm : 0 < m) : 2 ≤ ratio m ^ m := by
  have hp : (0 : ℚ) < m := by exact_mod_cast hm
  have h := one_add_mul_le_pow (a := 1 / (m : ℚ)) (by
    have : 0 < 1 / (m : ℚ) := by positivity
    linarith) m
  unfold ratio
  apply le_trans _ h
  rw [mul_one_div_cancel hp.ne']
  norm_num

/-- Bounded scan, with the last index as a fallback. -/
def index (l r x : ℚ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if x ≤ l * r ^ n then index l r x n else n+1

theorem index_le (l r x : ℚ) (n : ℕ) : index l r x n ≤ n := by
  induction n with
  | zero => simp [index]
  | succ n ih =>
    rw [index]
    split <;> omega

theorem index_spec {l x r : ℚ} (hl : 0 < l) (hr : 1 ≤ r)
    (hx : l ≤ x) (n : ℕ) (hu : x ≤ l * r ^ n) :
    x ≤ l * r ^ index l r x n ∧ l * r ^ index l r x n ≤ r * x := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one] at hu
    simp only [index, pow_zero, mul_one]
    exact ⟨hu, hx.trans (le_mul_of_one_le_left (hl.le.trans hx) hr)⟩
  | succ n ih =>
    rw [index]
    split
    · exact ih (by assumption)
    · rename_i h
      refine ⟨hu, ?_⟩
      rw [pow_succ, ← mul_assoc, mul_comm r x]
      exact mul_le_mul_of_nonneg_right (not_le.mp h).le (by linarith)

structure Grid where
  l : ℚ
  m : ℕ
  bits : ℕ
  pos : 0 < l
  steps : 0 < m

namespace Grid
variable (G : Grid)
def unit : ℚ := G.l / G.m
def last : ℕ := G.m * G.bits
def value (j : ℕ) := ⌈(G.l * ratio G.m ^ j) / G.unit⌉₊
def round (x : ℚ) := G.value (index G.l (ratio G.m) x G.last)

theorem unit_pos : 0 < G.unit := div_pos G.pos (by exact_mod_cast G.steps)

theorem reach : G.l * 2 ^ G.bits ≤ G.l * ratio G.m ^ G.last := by
  rw [last, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (doubles G.steps) _) G.pos.le

theorem round_spec {x : ℚ} (hx : G.l ≤ x) (hu : x ≤ G.l * 2 ^ G.bits) :
    x ≤ G.unit * G.round x ∧ G.unit * G.round x ≤ loss G.m * x := by
  let v := G.l * ratio G.m ^ index G.l (ratio G.m) x G.last
  have hv : x ≤ v ∧ v ≤ ratio G.m * x :=
    index_spec G.pos (ratio_ge _) hx _ (hu.trans G.reach)
  have he : G.round x = ⌈v / G.unit⌉₊ := rfl
  have hv0 := G.pos.le.trans (hx.trans hv.1)
  have hp := G.unit_pos
  rw [he]
  constructor
  · exact hv.1.trans ((div_le_iff₀' hp).mp (Nat.le_ceil _))
  · have hb := mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (div_nonneg hv0 hp.le)).le hp.le
    rw [mul_add, mul_div_cancel₀ _ hp.ne', mul_one] at hb
    refine hb.trans ((add_le_add hv.2 (div_le_div_of_nonneg_right hx
      (Nat.cast_nonneg G.m))).trans ?_)
    unfold ratio loss
    exact le_of_eq (by ring)

theorem round_pos (x : ℚ) : 0 < G.round x := by
  exact Nat.ceil_pos.mpr (div_pos (mul_pos G.pos (pow_pos
    (lt_of_lt_of_le zero_lt_one (ratio_ge _)) _)) G.unit_pos)

variable {ι : Type} (X : Instance ι)

/-- The new instance has the same labels, start times and stop times. -/
def rounded : Instance ι :=
  X.resize (fun i => (G.round (X.height i) : ℚ)) fun i => by
    exact_mod_cast G.round_pos (X.height i)

theorem integral : (G.rounded X).Integral (fun i => G.round (X.height i)) := fun _ => rfl

variable [Fintype ι]

theorem class_bound :
    (Finset.univ.image (G.rounded X).height).card ≤ G.m * G.bits + 1 := by
  let v : ℕ → ℚ := fun j => G.value j
  have hs : Finset.univ.image (G.rounded X).height ⊆
      (Finset.range (G.last+1)).image v := by
    apply Finset.image_subset_iff.mpr
    intro i _
    exact Finset.mem_image.mpr ⟨index G.l (ratio G.m) (X.height i) G.last,
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (index_le _ _ _ _)), rfl⟩
  exact ((Finset.card_le_card hs).trans Finset.card_image_le).trans
    (Finset.card_range _).le

structure Covers : Prop where
  lower : ∀ i, G.l ≤ X.height i
  upper : X.peak ≤ G.l * 2 ^ G.bits

variable {G X}

theorem Covers.spec (h : G.Covers X) (i : ι) :
    X.height i ≤ G.unit * (G.rounded X).height i ∧
    G.unit * (G.rounded X).height i ≤ loss G.m * X.height i :=
  G.round_spec (h.lower i) ((X.height_le_peak i).trans h.upper)

theorem Covers.peak_transfer (h : G.Covers X) :
    G.unit * (G.rounded X).peak ≤ loss G.m * X.peak := by
  rw [mul_comm, ← le_div_iff₀ G.unit_pos]
  apply Instance.peak_le
  intro t
  rw [le_div_iff₀' G.unit_pos]
  change G.unit * (∑ i ∈ X.live t, (G.rounded X).height i) ≤ _
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => (h.spec i).2)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (X.load_le_peak t) (zero_le_one.trans (loss_ge _))

theorem Covers.peak_bound (h : G.Covers X) :
    ⌈(G.rounded X).peak⌉₊ ≤ (G.m + 2) * 2 ^ G.bits := by
  rw [Nat.ceil_le, ← mul_le_mul_iff_right₀ G.unit_pos]
  refine h.peak_transfer.trans ((mul_le_mul_of_nonneg_left h.upper
    (zero_le_one.trans (loss_ge _))).trans ?_)
  have hp : (0 : ℚ) < G.m := by exact_mod_cast G.steps
  push_cast
  unfold loss unit
  exact le_of_eq (by field_simp)

theorem Covers.up (h : G.Covers X) {y : ι → ℝ} {H : ℝ} (hy : X.Fits y H) :
    (G.rounded X).Fits (fun i => (↑(loss G.m / G.unit) : ℝ) * y i)
      (↑(loss G.m / G.unit) * H) := by
  have hh0 : 0 ≤ loss G.m / G.unit := div_nonneg (zero_le_one.trans (loss_ge G.m)) G.unit_pos.le
  apply hy.dilate (Y := G.rounded X) (c := ↑(loss G.m / G.unit)) (by exact_mod_cast hh0) (fun _ _ hm => hm)
  intro i
  have hh : (G.rounded X).height i ≤ loss G.m / G.unit * X.height i := by
    rw [div_mul_eq_mul_div, le_div_iff₀' G.unit_pos]
    exact (h.spec i).2
  exact_mod_cast hh

theorem Covers.down (h : G.Covers X) {y : ι → ℝ} {H : ℝ}
    (hy : (G.rounded X).Fits y H) :
    X.Fits (fun i => (G.unit : ℝ) * y i) (G.unit * H) :=
  hy.dilate (by exact_mod_cast G.unit_pos.le) (fun _ _ hm => hm)
    (fun i => by exact_mod_cast (h.spec i).1)

/-- Approximation transfer for any solution of the reduced problem. -/
theorem Covers.transfer (h : G.Covers X) {y : ι → ℝ} {H α : ℝ}
    (hy : (G.rounded X).Approx α y H) :
    X.Approx (α * loss G.m) (fun i => (G.unit : ℝ) * y i) (G.unit * H) := by
  refine ⟨h.down hy.1, ?_⟩
  rintro T ⟨z, hz⟩
  have hp : (0 : ℝ) < G.unit := by exact_mod_cast G.unit_pos
  apply (mul_le_mul_of_nonneg_left (hy.2 _ ⟨_, h.up hz⟩) hp.le).trans
  rw [Rat.cast_div]
  exact le_of_eq (by field_simp)

variable [DecidableEq ι]

def solve (G : Grid) (X : Instance ι) (ids : List ι) : Option (ℚ × (ι → ℚ)) :=
  ((G.rounded X).exactSearch (fun i => G.round (X.height i)) ids).map
    fun p => (G.unit * p.1, fun i => G.unit * p.2 i)

theorem Covers.solve_correct (h : G.Covers X) {ids : List ι}
    (hn : ids.Nodup) (all : ∀ i, i ∈ ids) :
    ∃ C x, G.solve X ids = some (C, x) ∧ X.Approx (loss G.m) (fun i => (x i : ℝ)) C := by
  obtain ⟨C,x,he,hx,best⟩ := (G.integral X).search hn all
  have sol : (G.rounded X).Approx 1 (fun i => (x i : ℝ)) C :=
    ⟨hx, fun T hf => by simpa using best T hf⟩
  unfold solve
  rw [he]
  refine ⟨_, _, rfl, ?_⟩
  simpa using h.transfer sol

end Grid
end DSA.Rounding
