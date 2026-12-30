/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepExtract

@[expose] public section

/-! Every complete accepted row yields a valid rational packing of exactly the recorded credit. The proof reconstructs the explicit scene and certifies the stored cells. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


omit [Fintype ι] in
theorem FitsRow.valid (hf : FitsRow D 0 0 m F L w)
    (hc : L.Certified D.T D.R D.a g 0 m F.answer) :
    X.Valid (result D F) ∧ X.value (result D F).tasks =
      L.earnings X w 0 m + X.value F.answer.tasks := by
  obtain ⟨hv,he⟩ := hc.finish hf.sample.physical.toFeasible D.hc.le
  have ht : (result D F).tasks = (L.core X F.answer).tasks := by
    change assignedNames m F ∪ F.answer.tasks = (L.H ∪ L.F) ∪ F.answer.tasks
    rw [hf.names]
  have ha (i : ι) : (result D F).addr i = (L.core X F.answer).addr i := by
    dsimp only [result,concat,combine,readLabels,core,labels]
    simp only [hf.names]
    split
    next hi => erw [hf.base hi,←hf.side,ite_eq_left hi]; rfl
    next hi => erw [ite_eq_right hi]
  have ha' : (result D F).addr = (L.core X F.answer).addr := funext ha
  rw [Instance.Valid,ht,ha',hf.sample.earnings_all]
  exact ⟨hv,he⟩

omit [Fintype ι] in
theorem frameEnds {T : Schedule X m} {R : ℚ} :
    (L.gate T R w 0 0).previous = none ∧ (L.gate T R w 0 m).following = none := by
  refine ⟨rfl,?_⟩
  change L.meter T R m = none
  rw [meter,ite_eq_right]
  rintro ⟨i,hi⟩
  exact (T.ends i).not_ge (mem_filter.mp hi).2.2

theorem GoodRow.complete (h : GoodRow D 0 0 g p b F) (hl : startTime p = 0)
    (hu : startTime b = m) (hm : 0 < m) (hp : p.1.previous = none) (hb : b.1.following = none) :
    X.Valid (result D F) ∧ X.value (result D F).tasks = F.credit := by
  have hh := h.cart.panel (by omega)
  rw [hl,hu] at hh
  have hf : Full D.T D.R D.M F.frame := ⟨hh.toStrip,fun _ =>
    (congrArg Fence.previous hh.start).trans hp,fun _ =>
    (congrArg Fence.following hh.stop).trans hb⟩
  obtain ⟨L,w,hs,hw⟩ := hf.wired D.side
  have hc := hw.physical D.narrow
  have hfit : FitsRow D 0 0 m F L w := by
    refine ⟨⟨D.hr,D.hc,hw.listed,hc,hw.separate,hw.witnesses⟩,hs,?_⟩
    intro t _ ht
    rw [projection_zero,hw.canonical hc D.hr ht]
  have hs' := h.sound L w
  rw [hl,hu] at hs'
  obtain ⟨hv,he⟩ := hs' hfit
  rw [he]
  exact hfit.valid hv

end Scene
end SAP.Quantitative.Saturation
