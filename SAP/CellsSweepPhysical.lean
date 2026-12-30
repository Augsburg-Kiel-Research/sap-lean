/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepMenu

@[expose] public section

/-! The path conditions used by the recursive sweep, including actual minima and their attainment. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

variable {ι : Type} (L : Scene ι) (X : Instance ι) (R : ℚ)

structure Physical : Prop extends L.Feasible X R where
  narrow : 0 < L.κ ∧ L.κ ≤ 1/10
  tall_min : ∀ A ∈ L.H, 0 ≤ L.v A ∧ L.v A ≤ r X A ∧ (L.v A = r X A ∨
    ∃ j ∈ L.F, L.Pair X A j ∧ r X A - X.height j = L.v A)
  floor_min : ∀ j ∈ L.F, 0 ≤ L.u j ∧
    ∃ A ∈ L.H, L.Pair X A j ∧ r X A - X.height j = L.u j
  lower : ∀ A ∈ L.H, ∀ j ∈ L.F, L.Pair X A j →
    L.v A ≤ r X A - X.height j ∧ L.u j ≤ r X A - X.height j
  clear : ∀ A ∈ L.H, L.v A/2^154 ≤ L.main A ∧ L.v A/2^154 ≤ L.cover X A
  wide : ∀ A ∈ L.H, r X A/2^96 ≤ L.band A ∧ L.band A ≤ r X A
  walls : ∀ j ∈ L.F, L.u j/2^154 ≤ L.bottom j ∧ L.bottom j ≤ L.u j ∧ L.edge j ≤ 2*X.height j

variable {X L R} {A j k : ι}

theorem Physical.thin (h : L.Physical X R) (hj : j ∈ L.F) : 9 * L.u j ≤ X.height j := by
  obtain ⟨hl,A,hA,hp,e⟩ := h.floor_min j hj
  have hn := (h.tall_min A hA).1.trans (h.tall_min A hA).2.1
  linarith only [e,hp.2,mul_le_mul_of_nonneg_right h.narrow.2 hn]

theorem Physical.top (h : L.Physical X R) (hj : j ∈ L.F) : X.height j ≤ R :=
  (le_add_of_nonneg_left (h.body j hj).1).trans (h.body j hj).2.1

theorem Physical.stack_bound (h : L.Physical X R) (hA : A ∈ L.H)
    (hj : j ∈ L.F) (hk : k ∈ L.F) (hjA : X.Meet j A) (hkA : X.Meet k A)
    (hne : j ≠ k) (hm : X.Meet j k) : X.height j + X.height k ≤ r X A := by
  have hl := (h.tall _ hA).2.1
  rcases h.stack _ hj _ hk hne hm with hs|hs
  · linarith only [hs,(h.body _ hj).1,h.split _ hk _ hA hkA,hl]
  · linarith only [hs,(h.body _ hk).1,h.split _ hj _ hA hjA,hl]

theorem Physical.unique (h : L.Physical X R) (hA : A ∈ L.H)
    (hj : j ∈ L.F) (hk : k ∈ L.F) (hjA : L.Pair X A j) (hkA : L.Pair X A k)
    (hm : X.Meet j k) : j = k := by
  by_contra he
  have hu := h.stack_bound hA hj hk hjA.1 hkA.1 he hm
  have hr := (h.tall_min A hA).1.trans (h.tall_min A hA).2.1
  linarith only [hu,hjA.2,hkA.2,mul_le_mul_of_nonneg_right h.narrow.2 hr,X.pos j,X.pos k]

end Scene
end SAP.Quantitative.Saturation
