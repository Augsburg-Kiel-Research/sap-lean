/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerGreedy

@[expose] public section

/-!
A band at the selected scale yields a family of permitted whole cells.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
set_option exponentiation.threshold 2048

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Layout
variable (U : Layout Q c) {i j k A B : ι}

abbrev size (i : ι) := Q.M U.G i

def Good (Z : Rack) (i : ι) := i ∈ Q.S ∧ Tiny.omitted (level (U.size i)/8) ≠ Z.a ∧
  Palette.rank Z.a (U.size i) = Z.g ∧ Q.P.r = Z.R

def options (Z : Rack) (i : ι) : Finset Z.Id :=
  univ.filter fun p => U.scene.Free Q.X i (Z.slot p) ∧ Q.h i ≤ Cells.delta accuracy * Z.width p

def Can (Z : Rack) (u : Finset ι) (credit : ι → ℚ) (cap : Z.Id → ℚ) :=
  Z.Plan Q.X u (U.options Z) credit cap

structure Band (i : ι) (m l r : ℚ) (d : Bool) : Prop where
  free : U.Free i d (l*m) (r*m)
  low : U.size i/2^55 ≤ l*m
  high : r*m ≤ U.size i
  close : U.size i ≤ 2^20*m

variable {U} {Z : Rack} {u : Finset ι} {d : Bool} {m l r q : ℚ}
    {credit : ι → ℚ} {cap : Z.Id → ℚ}

theorem size_pos (U : Layout Q c) (hi : i ∈ Q.S) : 0 < U.size i :=
  Data.M_pos hi U.floor_sub

theorem Band.inside (h : U.Band i m l r d) (hi : U.Good Z i) :
    Z.Inside (U.size i) (l*m) (r*m) :=
  ⟨U.size_pos hi.1,hi.2.1,hi.2.2.1,h.low,h.high,
    ((Q.M_le U.G i).trans (Data.boundsS hi.1).2.1).trans_eq hi.2.2.2⟩

theorem Band.support (h : U.Band i m l r d) (hi : U.Good Z i) :
    Z.cells d (l*m) (r*m) ⊆ U.options Z i := by
  intro p hp
  obtain ⟨he,hl,hr⟩ := Z.mem.mp hp
  exact mem_filter.mpr ⟨mem_univ _,h.free.cell he hl hr,
    (h.inside hi).tiny hp (Data.M_strict hi.1 U.floor_sub)⟩

theorem Band.width (h : U.Band i m l r d) (hi : U.Good Z i) (hq : q ≤ r-l-1/2^80) :
    q*m ≤ (Z.cells d (l*m) (r*m)).sum Z.width := by
  have hm : 0 ≤ m := by linarith only [h.close,U.size_pos hi.1]
  apply le_trans _ ((h.inside hi).total d)
  linarith only [mul_le_mul_of_nonneg_right hq hm,h.close]

theorem uniform {s : ι → ℚ} {K rate : ℚ} {n : ℕ}
    (hu : ∀ i ∈ u, U.Good Z i) (h : Rack.Cumulative Q.X u s K)
    (hl : 0 < l) (hr : 0 < r) (hn : r ≤ l*(101/100)^n)
    (hq : 0 < q) (he : q ≤ r-l-1/2^80)
    (hc : 0 ≤ rate) (hcredit : ∀ i ∈ u, credit i = rate)
    (hb : ∀ i ∈ u, ∃ d, U.Band i (s i) l r d)
    (hk : ∀ p, (1+n/100)*K*(rate/q) ≤ cap p) :
    U.Can Z u credit cap := by
  have hh (i : ι) : ∃ d, i ∈ u → U.Band i (s i) l r d := by
    by_cases hi : i ∈ u
    · obtain ⟨d,hd⟩ := hb i hi
      exact ⟨d,fun _ => hd⟩
    exact ⟨false,fun h => (hi h).elim⟩
  obtain ⟨d,hd⟩ := Classical.skolem.mp hh
  let opts := fun i => Z.cells (d i) (l*s i) (r*s i)
  have hy : Z.Plan Q.X u opts credit cap := by
    refine Rack.uniform h hl hr hn hq hc hcredit (fun i hi => (hd i hi).width (hu i hi) he) ?_ hk
    intro i hi p hp
    obtain ⟨_,hl,hr⟩ := Z.mem.mp hp
    exact ⟨hl,(Z.left_lt p).le.trans hr⟩
  exact hy.relax (fun i hi => (hd i hi).support (hu i hi)) (fun _ _ => rfl) (fun _ => le_rfl)

end Layout
end
end SAP.Quantitative.Owner
