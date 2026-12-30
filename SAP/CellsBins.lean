/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSaturation

@[expose] public section

/-! Shifted geometric bins and the number of bins meeting a closed interval. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

structure Mesh where
  q : ℝ
  N : ℕ
  q1 : 1 < q
  n0 : 0 < N

namespace Mesh
variable (G : Mesh) (a : ℕ) (j : ℤ)
def V := G.q^G.N
def edge := (a:ℤ)+j*G.N
def low := G.q^((a:ℤ)+j*G.N)
def rank (x : ℝ) : ℤ :=
  if h : 0 < x then (exists_mem_Ico_zpow h G.q1).choose else 0
def bin (x : ℝ) := (G.rank x - (a:ℤ))/(G.N:ℤ)
def base (x : ℝ) := G.low a (G.bin a x)
def phase (k : ℤ) := (k % (G.N:ℤ)).toNat

theorem qp : 0 < G.q := zero_lt_one.trans G.q1
theorem large : 1 < G.V := one_lt_pow₀ G.q1 G.n0.ne'
theorem pos : 0 < G.low a j := zpow_pos G.qp _
theorem next : G.low a (j+1) = G.low a j * G.V := by
  rw [low,add_mul,one_mul,←add_assoc,zpow_add₀ G.qp.ne',zpow_natCast]
  rfl
theorem more (n : ℕ) : G.low a (j+n) = G.low a j * G.V^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_add_one,←add_assoc,next,ih,pow_succ,mul_assoc]

theorem strict : StrictMono (G.low a) := by
  intro i j h
  exact zpow_right_strictMono₀ G.q1
    (add_lt_add_right (mul_lt_mul_of_pos_right h (show 0 < (G.N:ℤ) by exact_mod_cast G.n0)) _)

variable {j a} {x : ℝ}
theorem at_rank (hx : 0 < x) : G.q^(G.rank x) ≤ x ∧ x < G.q^(G.rank x+1) := by
  rw [rank,dite_eq_left hx]
  exact (exists_mem_Ico_zpow hx G.q1).choose_spec

theorem edge_le : G.edge a (G.bin a x) ≤ G.rank x ∧
    G.rank x < G.edge a (G.bin a x+1) := by
  have hn := show 0 < (G.N:ℤ) by exact_mod_cast G.n0
  have e := Int.emod_add_mul_ediv (G.rank x-a) G.N
  rw [mul_comm] at e
  have := Int.emod_nonneg (G.rank x-a) hn.ne'
  have := Int.emod_lt_of_pos (G.rank x-a) hn
  unfold bin edge
  rw [add_mul,one_mul]
  omega

theorem bracket (a : ℕ) (hx : 0 < x) : G.base a x ≤ x ∧ x < G.base a x * G.V := by
  obtain ⟨hl,hu⟩ := G.at_rank hx
  obtain ⟨hb,ht⟩ := G.edge_le (a := a) (x := x)
  have st := (zpow_right_strictMono₀ G.q1).monotone
  rw [base,←next]
  exact ⟨(st hb).trans hl,hu.trans_le (st (by omega : G.rank x+1 ≤ G.edge a (G.bin a x+1)))⟩

theorem interior (hx : 0 < x) (ha : a ∈ range G.N) (hm : G.phase (G.rank x) ≠ a)
    (hp : G.phase (G.rank x+1) ≠ a) :
    G.q*G.base a x ≤ x ∧ G.q*x < G.base a x * G.V := by
  have ph (k : ℤ) : G.phase (G.edge a k) = a := by
    rw [phase,edge,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega)
      (by have := mem_range.mp ha; omega),Int.toNat_natCast]
  obtain ⟨hb,ht⟩ := G.edge_le (a := a) (x := x)
  have hl := lt_of_le_of_ne hb (fun e => hm (e ▸ ph _))
  have hu : G.rank x+1 < G.edge a (G.bin a x+1) := by
    apply lt_of_le_of_ne (by omega)
    exact fun e => hp (e.symm ▸ ph _)
  have st := (zpow_right_strictMono₀ G.q1).monotone
  have plus (k : ℤ) : G.q*G.q^k = G.q^(k+1) := by rw [zpow_add₀ G.qp.ne',zpow_one,mul_comm]
  unfold base
  rw [←next]
  refine ⟨?_,(mul_lt_mul_of_pos_left (G.at_rank hx).2 G.qp).trans_le ?_⟩
  · rw [low,plus]
    exact (st (show G.edge a (G.bin a x)+1 ≤ G.rank x by omega)).trans (G.at_rank hx).1
  · rw [plus]
    exact st (show G.rank x+1+1 ≤ G.edge a (G.bin a x+1) by omega)

def window (a : ℕ) (x : ℝ) (n : ℕ) :=
  Finset.Icc (G.bin a x - (n:ℤ)) (G.bin a x)

theorem count (n : ℕ) : (G.window a x n).card = n+1 := by
  rw [window,Int.card_Icc]
  omega

theorem inside {y : ℝ} (a : ℕ) (n : ℕ) (hy : 0 < y) (hx : y ≤ x) (hn : x ≤ y*G.V^n) :
    G.bin a y ∈ G.window a x n := by
  obtain ⟨hl,hu⟩ := G.bracket a hy
  obtain ⟨hb,ht⟩ := G.bracket a (hy.trans_le hx)
  rw [base,←next] at hu ht
  have e := G.strict a |>.lt_iff_lt |>.mp ((hl.trans hx).trans_lt ht)
  have f := hb.trans_lt (hn.trans_lt (mul_lt_mul_of_pos_right hu
    (pow_pos (zero_lt_one.trans G.large) n)))
  rw [←more] at f
  have k := G.strict a |>.lt_iff_lt |>.mp f
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem outside (a : ℕ) (n : ℕ) {y : ℝ} (hy : 0 < y) (hx : 0 < x) (h : x*G.V ≤ y) :
    G.bin a y ∉ G.window a x n := by
  intro hi
  have h0 := (mem_Icc.mp hi).2
  have h1 := (G.strict a).monotone h0
  have h2 := (G.bracket a hy).2
  exact (not_lt.mpr h) (h2.trans_le (mul_le_mul_of_nonneg_right
    (h1.trans (G.bracket a hx).1) (zero_lt_one.trans G.large).le))

end Mesh
end
end SAP.Quantitative.Saturation
