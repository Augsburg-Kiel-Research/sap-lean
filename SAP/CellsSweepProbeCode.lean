/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepProbe

@[expose] public section

/-! Coding a probe uses one direction, one bottom bucket and one truncated height bucket. Equal height buckets force a common slot. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

def kind (T : Schedule X m) (t : ℕ) (j : ι) :=
  if T.last j < t then 0 else if t < T.first j then 1 else (2 : ℕ)

def stamp (T : Schedule X m) (L : Scene ι) (t : ℕ) (x : ℚ) (n : ℕ) (j : ι) :=
  (kind T t j, min n ⌊X.height j / x⌋₊, ⌊L.bottom j / x⌋₊)

variable {x : ℚ} {n : ℕ}

theorem shared_height (h : L.Physical X R) (hx : 0 < x)
    (hj : x ≤ X.height j) (hk : k ∈ L.F) (hu : L.u k < n*x)
    (he : min n ⌊X.height j / x⌋₊ = min n ⌊X.height k / x⌋₊) :
    L.u k ≤ X.height j := by
  have hp := Nat.floor_le (div_nonneg (X.pos j).le hx.le)
  by_cases hn : n ≤ ⌊X.height j / x⌋₊
  · exact hu.le.trans ((le_div_iff₀ hx).mp ((Nat.cast_le.mpr hn).trans hp))
  have hl := lt_of_not_ge hn
  rw [min_eq_right hl.le] at he
  have hn' : ⌊X.height k / x⌋₊ < n := lt_of_not_ge fun e =>
    hl.ne (he.trans (min_eq_left e))
  rw [min_eq_right hn'.le] at he
  have hv := Nat.lt_floor_add_one (X.height k / x)
  rw [←he] at hv
  linarith only [h.thin hk,(div_lt_iff₀ hx).mp hv,(le_div_iff₀ hx).mp hp,hj,hx]

theorem shared_slot (h : L.Physical X R) (hr : 0 ≤ R) (hj : j ∈ L.F) (hk : k ∈ L.F)
    (hu : L.u k ≤ X.height j) (hv : L.u j ≤ X.height k)
    (hp : L.probe T R j t) (hq : L.probe T R k t)
    (he : kind T t j = kind T t k) : X.Meet j k := by
  have hj' := T.length j
  have hk' := T.length k
  rcases hp with hp|hp|hp <;> rcases hq with hq|hq|hq
  · exact hp.meet hq
  · unfold kind at he; have := hq.1; unfold Here at hp; split_ifs at he ; omega
  · unfold kind at he; have := hq.1; unfold Here at hp; split_ifs at he <;> omega
  · unfold kind at he; have := hp.1; unfold Here at hq; split_ifs at he ; omega
  · exact (Path.Board.meet_iff T _ _).mp
      ⟨hq.cross h hr hj hv hp,hp.cross h hr hk hu hq⟩
  · unfold kind at he; have := hp.1; have := hq.1; split_ifs at he ; omega
  · unfold kind at he; have := hp.1; unfold Here at hq; split_ifs at he <;> omega
  · unfold kind at he; have := hp.1; have := hq.1; split_ifs at he ; omega
  exact (Path.Board.meet_iff T _ _).mp
    ⟨hp.cross h hr hk hu hq,hq.cross h hr hj hv hp⟩

theorem same_bottom (h : L.Physical X R) (hx : 0 < x) (hj : j ∈ L.F) (hk : k ∈ L.F)
    (hj' : x ≤ X.height j) (hk' : x ≤ X.height k)
    (hm : X.Meet j k) (he : ⌊L.bottom j / x⌋₊ = ⌊L.bottom k / x⌋₊) : j = k := by
  by_contra hn
  have far {i j : ι} (hi : i ∈ L.F) (hij : L.bottom i+x ≤ L.bottom j) :
      ⌊L.bottom i / x⌋₊ < ⌊L.bottom j / x⌋₊ := by
    have hu := Nat.floor_le (div_nonneg (h.body i hi).1 hx.le)
    exact Nat.succ_le_iff.mp (Nat.le_floor (by
      push_cast
      apply (le_div_iff₀ hx).mpr
      linarith only [(le_div_iff₀ hx).mp hu,hij]))
  rcases h.stack _ hj _ hk hn hm with hs|hs
  · exact (far hj ((add_le_add_right hj' _).trans hs)).ne he
  exact (far hk ((add_le_add_right hk' _).trans hs)).ne' he

end Scene
end SAP.Quantitative.Saturation
