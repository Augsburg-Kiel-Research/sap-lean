/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepChoose

@[expose] public section

/-! The bottom pass also admits zero slack. Its artificial palette cannot contain any input task, so it exactly optimizes credits. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}

variable {E es : List (Step ι m)} {e : Step ι m}


namespace Book
variable (C : Book ι (Parcel ι) m) (T : Schedule X m)

theorem bare (hc : 2*C.R < X.capacity) (hl : ∀ i, level C.a (C.g+1) ≤ X.height i)
    {is : List C.Index} (hp : C.Path is) :
    ∃ b ∈ C.select T hc, C.charge is ≤ C.charge b.choices := by
  let A := Palette.board T C.R C.a C.g
  have hh := Palette.geometry T C.R C.a C.g hc.le
  let z : ι → Fin C.count → ℚ := fun _ _ => 0
  have hz : Fractional X A.width accuracy z :=
    ⟨hh.positive,fun _ _ => le_rfl,fun _ => by simp [z],
      fun _ _ h => False.elim (lt_irrefl _ h),fun c _ => by simpa [z] using (hh.positive c).le⟩
  obtain ⟨hv,hs⟩ := (C.arrival T).run_spec (C.program T) C.keep C.row A C.ts
    List.filter_sublist hh accuracy (by norm_num [accuracy]) (by norm_num [accuracy])
  obtain ⟨b,hb,he⟩ := hs (C.emit is) is ((C.emit_time T is).trans hp.time)
    (C.encode T (s := C.node) hp.sequence) z hz (fun _ _ h => False.elim (lt_irrefl _ h))
  have hem : Cells.assigned b.cell = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro i hi
    obtain ⟨c,hc⟩ := (assigned_iff b.cell i).mp hi
    obtain ⟨hl',hu⟩ := (hv _ hb).bounds _ _ hc
    exact (hl i).not_gt (palette_height (X := X) (i := i) (Palette.index C.R C.a C.g c).property
      (show X.height i ≤ A.width c by linarith only [hl',hu])).2
  have hzero : fractionalValue X z = 0 := by simp [fractionalValue,z]
  rw [C.pay_zero,C.pay_zero,zero_add,zero_add,hzero,mul_zero,add_zero,hem,
    show X.value ∅ = 0 by simp [Instance.value],add_zero] at he
  exact ⟨C.project b,Option.map_eq_some_iff.mpr ⟨b,hb,rfl⟩,he⟩

end Book

def zeroRow (D : Job X m) (g : ℤ) (p b : Vertex ι) (E : List (Step ι m)) :=
  let C := catalog D g p b E
  (C.select D.T D.hc).map fun y => bundle (C.steps y.choices)

theorem zeroRow_spec (hok : ∀ e ∈ E, StepOK D 0 0 g e)
    (hl : startTime p < startTime b) (hs : ∀ i, level D.a (g+1) ≤ X.height i) :
    (∀ F ∈ zeroRow D g p b E, GoodRow D 0 0 (g+1) p b F) ∧
    ∀ es, Tour E p b es → ∃ F ∈ zeroRow D g p b E, (bundle es).credit ≤ F.credit := by
  let C := catalog D g p b E
  have hv := (C.select_spec D.T D.hr D.hc).1
  constructor
  · intro F hF
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hF
    exact (C.toTour (hv _ hy).path.sequence).row hok
  intro es ht
  obtain ⟨is,hi,he⟩ := ht.path hok hl
  obtain ⟨y,hy,hh⟩ := C.bare D.T D.hc hs hi
  refine ⟨_,Option.map_eq_some_iff.mpr ⟨y,hy,rfl⟩,?_⟩
  have ha := C.prices hok hi
  rw [he] at ha
  change _ ≤ (bundle (C.steps y.choices)).credit
  rw [ha,C.prices hok (hv y hy).path]
  exact hh

end Scene
end SAP.Quantitative.Saturation
