/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlabWide

@[expose] public section

/-!
# A one-child dissection for wide windows

Choose a dyadic cell of length between four thirds and eight
thirds of the clipped window length. Nine shifts suffice for its
second quarter to be contained in the window, while the whole
window lies strictly inside the cell. The other children are the
first quarter and the right half.
-/
namespace SAP.Quantitative.Trim.Broad
open Tiny

structure Cell where
  n : ℤ
  k : ℤ
  deriving DecidableEq

namespace Cell
variable (Q : Cell)
def width := pow2 Q.n
def l := (Q.k:ℚ)*Q.width/9
def s := Q.l + Q.width/4
def t := Q.l + Q.width/2
def r := Q.l + Q.width

theorem pos : 0 < Q.width := positive _
theorem ls : Q.l < Q.s := lt_add_of_pos_right _ (by have := Q.pos; positivity)
theorem st : Q.s < Q.t := by unfold s t; linarith only [Q.pos]
theorem tr : Q.t < Q.r := by unfold t r; linarith only [Q.pos]
theorem size : Q.t - Q.s = Q.width/4 := by unfold s t; ring

def Holds (L R : ℚ) := Q.l < L ∧ L ≤ Q.s ∧ Q.t ≤ R ∧ R < Q.r

def index (L R : ℚ) := level (8*(R-L)/3)

def choose (L R : ℚ) : Cell :=
  let n := index L R
  let w := pow2 n
  let x := max (R-w) (L-w/4)
  ⟨n,⌊9*x/w⌋+1⟩

variable {Q} {L R : ℚ}

theorem scale (h : L < R) :
    let w := (choose L R).width
    4*(R-L) < 3*w ∧ 3*w ≤ 8*(R-L) := by
  have hw : 0 < 8*(R-L)/3 := by linarith only [h]
  obtain ⟨hl,hr⟩ := bracket hw
  change 4*(R-L) < 3*pow2 (level (8*(R-L)/3)) ∧ 3*pow2 (level (8*(R-L)/3)) ≤ _
  constructor <;> linarith only [hl,hr]

theorem holds (h : L < R) : (choose L R).Holds L R := by
  let Q := choose L R
  let w := Q.width
  let x := max (R-w) (L-w/4)
  have hw : 0 < w := Q.pos
  have low : 9*x < Q.k * w := (div_lt_iff₀ hw).mp (by
    change 9*x/w < ((⌊9*x/w⌋+1:ℤ):ℚ)
    rw [Int.cast_add,Int.cast_one]
    exact Int.lt_floor_add_one _)
  have high : (Q.k-1:ℚ)*w ≤ 9*x := (le_div_iff₀ hw).mp (by
    change ((⌊9*x/w⌋+1:ℤ):ℚ)-1 ≤ 9*x/w
    rw [Int.cast_add,Int.cast_one,add_sub_cancel_right]
    exact Int.floor_le _)
  have hx : x < Q.l := by
    change x < (Q.k:ℚ)*w/9
    linarith only [low]
  have hy : Q.l ≤ x+w/9 := by
    change (Q.k:ℚ)*w/9 ≤ _
    linarith only [high]
  have h₁ : R-w < Q.l := (le_max_left _ _).trans_lt hx
  have h₂ : L-w/4 < Q.l := (le_max_right _ _).trans_lt hx
  have h₃ : 4*(R-L) < 3*w := (scale h).1
  have h₄ : 3*w ≤ 8*(R-L) := (scale h).2
  change Q.l < L ∧ L ≤ Q.l+w/4 ∧ Q.l+w/2 ≤ R ∧ R < Q.l+w
  rcases max_choice (R-w) (L-w/4) with he|he <;> unfold x at hy <;> rw [he] at hy <;>
    repeat' constructor
  all_goals linarith only [hw,hy,h₁,h₂,h₃,h₄]

theorem fits {d : ℚ} (hd : 0 < d) (h : 4*d < R-L) :
    d < (choose L R).t - (choose L R).s := by
  have h' := (scale (L := L) (R := R) (by linarith only [h,hd])).1
  rw [size]
  linarith only [h',h,hd]

end Cell
end SAP.Quantitative.Trim.Broad
