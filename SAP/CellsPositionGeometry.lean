/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionScale

@[expose] public section

namespace SAP.Tiny.Grid
variable {G : Grid} {c : G.Cell} {s : ℚ} {b : ℝ}

theorem Location.displacement (loc : G.Location s b c) (hj : c.2.val ≠ G.n) :
    (1 - 8*(G.γ:ℝ))*b ≤ G.left c ∧ (G.right c:ℝ) ≤ b := by
  have hp := positive c.1
  have hg := G.pos
  have h₀ : pow2 c.1 ≤ G.source c := by
    rw [source,ite_eq_right hj]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (G.step_pos _).le)
  have hs := hp.le.trans h₀
  have hn : (c.2.val:ℚ)*G.step c.1 ≤ pow2 c.1 := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp c.2.isLt)
      (G.step_pos _).le).trans (G.full _).le
  have hd : (1-4*G.γ)*G.step c.1 ≤ G.width c.1 := by
    apply mul_le_mul_of_nonneg_right _ (G.step_pos _).le
    exact (le_mul_of_one_le_right (by linarith [G.small])
      (le_add_of_nonneg_right (sq_nonneg G.γ))).trans G.load_ratio
  have hw : G.source c + G.step c.1 ≤ G.left c + 8*G.γ*pow2 c.1 := by
    rw [source,ite_eq_right hj,left]
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg c.2.val),
      mul_le_mul_of_nonneg_left hn hg.le,show G.step c.1 = G.γ * pow2 c.1 from rfl]
  constructor
  · have hh := Rat.cast_le (K := ℝ) |>.mpr hw
    push_cast at hh
    have hu := (Rat.cast_le (K := ℝ) |>.mpr h₀).trans loc.lower
    linarith only [loc.upper,hh,mul_le_mul_of_nonneg_left hu (Rat.cast_nonneg.mpr hg.le)]
  · exact (Rat.cast_le.mpr ((G.ordinary c hj).trans
      (mul_le_of_le_one_left hs (by linarith)))).trans loc.lower

end SAP.Tiny.Grid

namespace SAP.Position
open Quantitative.Cutoff (e η n σ)
open Tiny (pow2)

abbrev Place := Bool × grid.Cell

namespace Ramp
variable (R : Ramp)

def width (p : Place) := R.bend (grid.right p.2) - R.bend (grid.left p.2)
def lo (C : ℚ) (p : Place) :=
  if p.1 then C - R.bend (grid.right p.2) else R.bend (grid.left p.2)
def hi (C : ℚ) (p : Place) := R.lo C p + R.width p
def Apart (C : ℚ) (p q : Place) := R.hi C p ≤ R.lo C q ∨ R.hi C q ≤ R.lo C p

theorem left_nonneg (c : grid.Cell) : 0 ≤ grid.left c :=
  (mul_nonneg (by linarith [grid.small]) (Tiny.positive c.1).le).trans (grid.band c).1

theorem ordered (c : grid.Cell) : grid.left c < grid.right c := by
  rw [Tiny.Grid.right]
  exact lt_add_of_pos_right _ (grid.width_pos _)

theorem width_pos (p : Place) : 0 < R.width p :=
  sub_pos.mpr (R.mono (ordered p.2))

theorem width_le (p : Place) : (1-3*e)*grid.width p.2.1 ≤ R.width p := by
  have h := R.increase (ordered p.2).le
  rwa [Tiny.Grid.right,add_sub_cancel_left] at h

theorem small {s h : ℚ} {b : ℝ} {p : Place} (hs : 0 < s)
    (loc : grid.Location s b p.2) (hh : h ≤ σ*s) :
    h ≤ Cells.delta η * R.width p := by
  have hd : 0 < Cells.delta η := Cells.delta_pos (by norm_num [η,e,n]) (by norm_num [η,e,n])
  have hw := R.width_le p
  have hu : grid.γ^3*s/128 ≤ R.width p := by
    linarith only [hw,loc.width,mul_le_mul_of_nonneg_right
      (show 1/2 ≤ 1-3*e by norm_num [e,n]) (grid.width_pos p.2.1).le]
  apply hh.trans
  apply (mul_le_mul_of_nonneg_right mesh_height hs.le).trans
  linarith only [mul_le_mul_of_nonneg_left hu hd.le]

theorem endpoints (C : ℚ) (p : Place) :
    (p.1 = false ∧ R.lo C p = R.bend (grid.left p.2) ∧ R.hi C p = R.bend (grid.right p.2)) ∨
    (p.1 = true ∧ R.lo C p = C - R.bend (grid.right p.2) ∧
      R.hi C p = C - R.bend (grid.left p.2)) := by
  cases h : p.1
  · exact .inl ⟨rfl,by simp [lo,h],by simp [hi,lo,h,width]⟩
  · exact .inr ⟨rfl,by simp [lo,h],by simp [hi,lo,h,width]⟩

variable {C r : ℚ} {p q : Place}

theorem stored (hr : 2*r ≤ C) (hp : grid.right p.2 ≤ r) :
    0 ≤ R.lo C p ∧ R.hi C p ≤ C ∧
      (R.hi C p ≤ r ∨ C-r ≤ R.lo C p) := by
  have hn := R.nonneg (left_nonneg p.2)
  have hw := R.mono (ordered p.2)
  have hu := (R.ceiling ((left_nonneg _).trans (ordered p.2).le)).trans hp
  rcases R.endpoints C p with ⟨_,h,h'⟩|⟨_,h,h'⟩
  · exact ⟨h.symm ▸ hn,by linarith,.inl (h'.trans_le hu)⟩
  · exact ⟨by linarith,by linarith,.inr (by linarith)⟩

theorem disjoint (hr : 2*r ≤ C) (hp : grid.right p.2 ≤ r) (hq : grid.right q.2 ≤ r)
    (ne : p ≠ q) : R.Apart C p q := by
  have hs (h : p.1 = q.1) := grid.apart p.2 q.2 (fun e => ne (Prod.ext h e))
  have hu := (R.ceiling ((left_nonneg _).trans (ordered p.2).le)).trans hp
  have hv := (R.ceiling ((left_nonneg _).trans (ordered q.2).le)).trans hq
  unfold Apart
  rcases R.endpoints C p with ⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rcases R.endpoints C q with ⟨x,y,z⟩|⟨x,y,z⟩
  · rw [c,z,y,b]
    exact (hs (a.trans x.symm)).imp (fun h => R.mono.monotone h) (fun h => R.mono.monotone h)
  · exact .inl (by linarith)
  · exact .inr (by linarith)
  · rcases hs (a.trans x.symm) with h|h
    · exact .inr (by linarith [R.mono.monotone h])
    · exact .inl (by linarith [R.mono.monotone h])

end Ramp
end SAP.Position
