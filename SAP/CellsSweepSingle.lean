/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepSafe

@[expose] public section

/-! The one-palette solver uses the fixed-path cell routine for all profit guesses. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {m : ℕ}
    (L : Scene ι) (T : Schedule X m) {R : ℚ} (hr : 2*R ≤ X.capacity)
    (a : ℕ) (g : ℤ)
open Fixed.Config

def Contains (X : Instance ι) (b : Answer ι) (i : ι) (p : Cell) :=
  Palette.lo X.capacity p ≤ b.addr i ∧
  b.addr i + X.height i ≤ Palette.lo X.capacity p + Palette.width p

def OnPalette (X : Instance ι) (R : ℚ) (a : ℕ) (g : ℤ) (b : Answer ι) :=
  X.Valid b ∧ ∀ i ∈ b.tasks, ∃ p ∈ Palette.palette R a g,
    L.Permit X a g i p ∧ Contains X b i p

variable [Fintype ι]
def config : Fixed.Config X m (Palette.palette R a g).card :=
  { (Palette.board T R a g).config (Palette.geometry T R a g hr) accuracy
      (by norm_num [accuracy]) (by norm_num [accuracy]) with
    permit i c := decide (L.Permit X a g i (Palette.index R a g c).val) }

def single : Answer ι :=
  let B := Palette.board T R a g
  let C := (L.config T hr a g).best
  let f := assigns C.witness
  ⟨C.answer, addresses X C.η B.lo B.width (B.group f) f⟩

theorem single_valid : L.OnPalette X R a g (L.single T hr a g) := by
  let B := Palette.board T R a g
  let C := L.config T hr a g
  have hw : C.best.width = B.width := C.best_parameters.1
  have hp := B.prepared (Palette.geometry T R a g hr) hw C.best.witness_ok
  refine ⟨hp.fits C.best.accuracy C.best.upper (fun i h =>
    (assigned_iff (assigns C.best.witness) i).mp h),?_⟩
  intro i hi
  obtain ⟨c,hc⟩ := (assigned_iff (assigns C.best.witness) i).mp hi
  refine ⟨_,(Palette.index R a g c).property,?_,
    hp.in_cell C.best.accuracy C.best.upper (B.grouped.mpr hc)⟩
  have hh := (C.best.allowed_pair hc).1
  rw [C.best_parameters.2.1] at hh
  exact of_decide_eq_true hh

theorem single_score {x : ι → Fin (Palette.palette R a g).card → ℚ}
    (hx : Fractional X (Palette.board T R a g).width accuracy x)
    (ha : ∀ i c, 0 < x i c → L.Permit X a g i (Palette.index R a g c).val) :
    (1-11*accuracy)*fractionalValue X x ≤ X.value (L.single T hr a g).tasks := by
  apply (L.config T hr a g).best_approx hx
  · exact fun i c h => decide_eq_true (ha i c h)
  · simp only [config,Board.config]; omega
  · simp only [config,Board.config]; omega

end Scene
end SAP.Quantitative.Saturation
