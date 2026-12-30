/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepRoute

@[expose] public section

/-! At each rank a single table call jointly selects the run decomposition, explicit charges and accepted tasks in the two palettes. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι σ E ν : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {a l u : ℕ} {g : ℤ} {ts : List (Fin m)}
    {P : SlotGraph ι σ E m (Palette.palette R a g).card 0}
    {B : Arrival ι E ν (Palette.palette R a g).card}
    {es : List E} {i : ι} {c : Fin (Palette.palette R a g).card}

variable [LinearOrder ι] [Fintype ι] [DecidableEq σ] [DecidableEq E] [DecidableEq ν] {n : ℕ}
    (keep : E → Bool) (rows : Fin n → Chains.Row σ E) (ts : List (Fin m))
    (hr : 0 ≤ R) (hc : 2*R < X.capacity)

def optimize (T : Schedule X m)
    (P : SlotGraph ι σ E m (Palette.palette R a g).card 0)
    (B : Arrival ι E ν (Palette.palette R a g).card) :=
  B.run P keep rows (Palette.board T R a g) ts (Palette.geometry T R a g hc.le)
    accuracy (by norm_num [accuracy]) (by norm_num [accuracy])

def output (b : Chains.Result ι E (Palette.palette R a g).card n) : Answer ι :=
  ⟨Cells.assigned b.cell,b.addr⟩

omit [DecidableEq σ] [DecidableEq E] [DecidableEq ν] in
include hr hc in
theorem sound {b : Chains.Result ι E (Palette.palette R a g).card n}
    (h : B.Coherent P keep rows (Palette.board T R a g) ts b)
    (hL : L.Trace T R a g P B ts b.route) :
    L.OnPalette X R a g (output b) ∧ ∀ i ∈ (output b).tasks, Window.Inside T ts i := by
  have hh (i : ι) (hi : i ∈ (output b).tasks) := (assigned_iff b.cell i).mp hi
  refine ⟨⟨h.fits,?_⟩,?_⟩
  · intro i hi
    obtain ⟨c,he⟩ := hh _ hi
    have hu := h.bounds _ _ he
    have hh : X.height i ≤ (Palette.board T R a g).width c := by
      linarith only [hu.1,hu.2]
    obtain ⟨hin,hp⟩ := h.allow _ _ he
    exact ⟨_,(Palette.index R a g c).property,(hL.permission hr hc hin hh).mp hp,hu⟩
  · intro i hi
    obtain ⟨c,he⟩ := hh _ hi
    exact (h.allow _ _ he).1

include hr hc in
theorem optimize_spec (ht : ts.Sublist (List.finRange m)) :
    let b := optimize keep rows ts hc T P B
    (∀ y ∈ b, B.Coherent P keep rows (Palette.board T R a g) ts y ∧
      ∀ L : Scene ι, L.Trace T R a g P B ts y.route →
        L.OnPalette X R a g (output y) ∧ ∀ i ∈ (output y).tasks, Window.Inside T ts i) ∧
    ∀ (L : Scene ι) es js, L.Trace T R a g P B ts es → Chains.Decomp P keep rows P.start es js →
      ∀ x, Fractional X (Palette.board T R a g).width accuracy x →
      (∀ i c, 0 < x i c → Window.Inside T ts i ∧
        L.Permit X a g i (Palette.index R a g c).val) →
      ∃ y ∈ b, P.pay es + Chains.credit rows js + (1-11*accuracy)*fractionalValue X x ≤
        P.pay y.route + Chains.credit rows y.rows + X.value (output y).tasks := by
  intro b
  obtain ⟨hv,hs⟩ := B.run_spec P keep rows (Palette.board T R a g) ts ht
    (Palette.geometry T R a g hc.le) accuracy (by norm_num [accuracy]) (by norm_num [accuracy])
  refine ⟨fun y hy => ⟨hv y hy,fun _ => sound keep rows ts hr hc (hv y hy)⟩,?_⟩
  intro L es js hL hd x hx hp
  apply hs es js hL.dates hd _ hx
  intro i c hi
  obtain ⟨hin,hp'⟩ := hp i c hi
  have he : Cells.delta accuracy ≤ 1 :=
    (Cells.delta_le_cube _).trans (by norm_num [accuracy])
  have hh := (hx.small i c hi).trans (mul_le_of_le_one_left (hx.positive c).le he)
  exact ⟨hin,(hL.permission hr hc hin hh).mpr hp'⟩

end Scene
end SAP.Quantitative.Saturation
