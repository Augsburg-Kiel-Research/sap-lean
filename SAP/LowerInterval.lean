/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerAnalytic
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! # Outward rounding on the nonnegative fixed-point grid -/

namespace SAP.Lower

structure Box where
  lo : ℕ
  hi : ℕ
  deriving Repr, DecidableEq

namespace Box

def scale : ℕ := 10^20
def ceil (a b : ℕ) := (a+b-1)/b

def ofNat (x : ℕ) : Box := ⟨x*scale,x*scale⟩
def ofRat (x y : ℕ) : Box := ⟨x*scale/y,ceil (x*scale) y⟩

instance : Add Box := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Sub Box := ⟨fun a b => ⟨a.lo-b.hi,a.hi-b.lo⟩⟩
instance : Mul Box := ⟨fun a b => ⟨a.lo*b.lo/scale,ceil (a.hi*b.hi) scale⟩⟩
instance : Div Box := ⟨fun a b => ⟨a.lo*scale/b.hi,ceil (a.hi*scale) b.lo⟩⟩

def sqrt (a : Box) : Box := ⟨Nat.sqrt (scale*a.lo), Nat.sqrt (scale*a.hi)+1⟩

def Holds (a : Box) (x : ℝ) : Prop := a.lo ≤ (scale:ℝ)*x ∧ (scale:ℝ)*x ≤ a.hi

theorem positive : 0 < (scale:ℝ) := by norm_num [scale]

theorem round_down (a b : ℕ) : (↑(a/b) : ℝ) * b ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

theorem round_up (a b : ℕ) (hb : 0 < b) : (a:ℝ) ≤ (ceil a b : ℝ)*b := by
  have he : a ≤ ceil a b*b := by
    have hh := Nat.div_add_mod (a+b-1) b
    have hr := Nat.mod_lt (a+b-1) hb
    unfold ceil
    rw [Nat.mul_comm]
    omega
  exact_mod_cast he

theorem nat_holds (n : ℕ) : (ofNat n).Holds n := by simp [Holds,ofNat,mul_comm]

theorem rat_holds (n m : ℕ) (hm : 0 < m) : (ofRat n m).Holds ((n:ℝ)/m) := by
  unfold Holds ofRat
  dsimp only
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  simpa only [Nat.cast_mul,mul_comm (n : ℝ) (scale:ℝ)] using
    And.intro (round_down (n*scale) m) (round_up (n*scale) m hm)

variable {a b : Box} {x y : ℝ}

theorem Holds.nonneg (ha : a.Holds x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans ha.1) positive

theorem Holds.add (ha : a.Holds x) (hb : b.Holds y) : (a+b).Holds (x+y) := by
  change ((a.lo+b.lo : ℕ) : ℝ) ≤ (scale:ℝ)*(x+y) ∧ (scale:ℝ)*(x+y) ≤ ↑(a.hi+b.hi : ℕ)
  rw [Nat.cast_add,Nat.cast_add,mul_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem Holds.sub (ha : a.Holds x) (hb : b.Holds y) (hy : y ≤ x) :
    (a-b).Holds (x-y) := by
  change ((a.lo-b.hi : ℕ) : ℝ) ≤ (scale:ℝ)*(x-y) ∧ (scale:ℝ)*(x-y) ≤ ↑(a.hi-b.lo : ℕ)
  rw [mul_sub]
  constructor
  · by_cases h : b.hi ≤ a.lo
    · rw [Nat.cast_sub h];exact sub_le_sub ha.1 hb.2
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hy positive.le)
  · have h : b.lo ≤ a.hi := by
      exact_mod_cast hb.1.trans ((mul_le_mul_of_nonneg_left hy positive.le).trans ha.2)
    rw [Nat.cast_sub h];exact sub_le_sub ha.2 hb.1

theorem Holds.mul (ha : a.Holds x) (hb : b.Holds y) : (a*b).Holds (x*y) := by
  have hp := positive
  have hl := round_down (a.lo*b.lo) scale
  have hu := round_up (a.hi*b.hi) scale (by exact_mod_cast hp)
  rw [Nat.cast_mul] at hl hu
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    exact (hl.trans (mul_le_mul ha.1 hb.1 (by positivity) (mul_nonneg hp.le ha.nonneg))).trans
      (le_of_eq (by ring))
  · apply (mul_le_mul_iff_left₀ hp).mp
    exact (le_of_eq (by ring : (scale:ℝ)*(x*y)*scale = (scale:ℝ)*x*((scale:ℝ)*y))).trans
      ((mul_le_mul ha.2 hb.2 (mul_nonneg hp.le hb.nonneg) (by positivity)).trans hu)

theorem Holds.div (ha : a.Holds x) (hb : b.Holds y) (hp : 0 < b.lo) :
    (a/b).Holds (x/y) := by
  have hs := positive
  have hy : 0 < y := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity : (0:ℝ) < b.lo) hb.1) hs.le
  have hl := round_down (a.lo*scale) b.hi
  have hu := round_up (a.hi*scale) b.lo hp
  rw [Nat.cast_mul] at hl hu
  constructor
  · apply (mul_le_mul_iff_left₀ (mul_pos hs hy)).mp
    refine le_trans (mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg _)) ?_
    exact (hl.trans (mul_le_mul_of_nonneg_right ha.1 hs.le)).trans
      (le_of_eq (by field_simp))
  · apply (mul_le_mul_iff_left₀ (mul_pos hs hy)).mp
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg _))
    exact (le_of_eq (by field_simp : (scale:ℝ)*(x/y)*((scale:ℝ)*y) = (scale:ℝ)*x*scale)).trans
      ((mul_le_mul_of_nonneg_right ha.2 hs.le).trans hu)

theorem Holds.sqrt (ha : a.Holds x) : a.sqrt.Holds √x := by
  have hl : (Nat.sqrt (scale*a.lo) : ℝ)^2 ≤ (scale:ℝ)*a.lo := by
    exact_mod_cast Nat.sqrt_le' (scale*a.lo)
  have hu : (scale:ℝ)*a.hi < (↑(Nat.sqrt (scale*a.hi)+1) : ℝ)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (scale*a.hi)
  have he : ((scale:ℝ)*√x)^2 = (scale:ℝ)*((scale:ℝ)*x) := by
    rw [mul_pow,Real.sq_sqrt ha.nonneg];ring
  unfold Holds Box.sqrt
  dsimp only
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left ha.1 positive.le,
      mul_nonneg positive.le (Real.sqrt_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_left ha.2 positive.le,
      Nat.cast_nonneg (α := ℝ) (Nat.sqrt (scale*a.hi)+1)]

end Box
end SAP.Lower
