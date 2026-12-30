/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepCoherent

@[expose] public section

/-! The selected tile sequence maximizes the joint objective up to the cell approximation factor, uniformly over comparison paths. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

namespace Book
open Path.Sweep (Here)
variable {ι α : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (C : Book ι α m)

structure Pick (C : Book ι α m) where
  choices : List C.Index
  placed : Answer ι

variable [LinearOrder ι] [Fintype ι] (hr : 0 ≤ C.R) (hc : 2*C.R < X.capacity)

def project (b : Chains.Result ι C.Arc C.count C.tiles.length) : Pick C :=
  ⟨b.rows,⟨Cells.assigned b.cell,b.addr⟩⟩

def select : Option (Pick C) :=
  (optimize (R := C.R) (a := C.a) (g := C.g) C.keep C.row C.ts hc T (C.program T)
    (C.arrival T)).map C.project

structure Valid (y : Pick C) : Prop where
  path : C.Path y.choices
  output : ∀ L, C.Represents T L y.choices → L.OnPalette X C.R C.a C.g y.placed ∧
    ∀ i ∈ y.placed.tasks, Window.Inside T C.ts i

include hr in
theorem select_spec :
    (∀ y ∈ C.select T hc, C.Valid T y) ∧
    ∀ (L : Scene ι) (is : List C.Index), C.Path is → C.Represents T L is →
      ∀ x, Fractional X (Palette.board T C.R C.a C.g).width accuracy x →
      (∀ i c, 0 < x i c → Window.Inside T C.ts i ∧ L.Permit X C.a C.g i (C.cell c)) →
      ∃ y ∈ C.select T hc, C.charge is + (1-11*accuracy)*fractionalValue X x ≤
        C.charge y.choices + X.value y.placed.tasks := by
  obtain ⟨hv,hs⟩ := optimize_spec (T := T) (P := C.program T) (B := C.arrival T)
    (R := C.R) (a := C.a) (g := C.g) C.keep C.row C.ts hr hc List.filter_sublist
  constructor
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨h,hh⟩ := hv _ hb
    obtain ⟨hd,he⟩ := C.decode_steps T h.chain
    have hp : C.Path b.rows := ⟨hd,by rw [← C.emit_time T b.rows,he]; exact h.time⟩
    refine ⟨hp,?_⟩
    intro L hL
    have ht := hL.trace hp
    change L.Trace T C.R C.a C.g (C.program T) (C.arrival T) C.ts (C.emit b.rows) at ht
    rw [he] at ht
    exact hh L ht
  intro L is hp hL x hx ho
  obtain ⟨b,hb,hh⟩ := hs L _ is (hL.trace hp) (C.encode T (s := C.node) hp.sequence) x hx ho
  rw [C.pay_zero,C.pay_zero,zero_add,zero_add] at hh
  exact ⟨C.project b,Option.map_eq_some_iff.mpr ⟨b,hb,rfl⟩,hh⟩

end Book

end Scene
end SAP.Quantitative.Saturation
