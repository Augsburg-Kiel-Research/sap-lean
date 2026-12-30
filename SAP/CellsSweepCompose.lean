/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepParcel

@[expose] public section

/-! Concatenating consecutive answers preserves all conditions and adds the objectives. The two exterior cuts are readable from the resulting stream. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [DecidableEq ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


namespace GoodRow

theorem empty : GoodRow D x y g p p (Parcel.empty ι) := by
  refine ⟨.inl ⟨rfl,rfl⟩,fun _ _ _ => ⟨Certified.empty,?_⟩⟩
  simp [Parcel.empty,Instance.skip,Instance.value,earnings]

theorem left (_h : GoodRow D x y g p b F) (h' : GoodRow D x y g b r' G)
    (hf : FitsRow D x (startTime p) (startTime r') (F.join (startTime b) G) L w) :
    FitsRow D x (startTime p) (startTime b) F L w := by
  refine ⟨hf.sample,hf.side,?_⟩
  intro t hl hu
  have he := hf.agree t hl (hu.trans_le h'.cart.le)
  simpa only [Parcel.join,ite_eq_left hu] using he

theorem right (h : GoodRow D x y g p b F) (_h' : GoodRow D x y g b r' G)
    (hf : FitsRow D x (startTime p) (startTime r') (F.join (startTime b) G) L w) :
    FitsRow D x (startTime b) (startTime r') G L w := by
  refine ⟨hf.sample,hf.side,?_⟩
  intro t hl hu
  have he := hf.agree t (h.cart.le.trans hl) hu
  simpa only [Parcel.join,ite_eq_right hl.not_gt] using he

theorem join (h : GoodRow D x y g p b F) (h' : GoodRow D x y g b r' G) :
    GoodRow D x y g p r' (F.join (startTime b) G) := by
  refine ⟨h.cart.trans h'.cart,?_⟩
  intro L w hf
  obtain ⟨hv,he⟩ := h.sound _ _ (h.left h' hf)
  obtain ⟨hv',he'⟩ := h'.sound _ _ (h.right h' hf)
  obtain ⟨hc,ha⟩ := hv.append hv' h.cart.le h'.cart.le
  refine ⟨hc,?_⟩
  dsimp only [Parcel.join]
  rw [ha,he,he',earnings_split h.cart.le h'.cart.le]
  ring

theorem gates (h : GoodRow D x y g p b F) (hl : startTime p < startTime b)
    (hf : FitsRow D x (startTime p) (startTime b) F L w) :
    p.1 = L.gate D.T D.R w x (startTime p) ∧ b.1 = L.gate D.T D.R w x (startTime b) ∧
    L.High D.T D.R (startTime p) (startTime b-1) y := by
  have hh := h.cart.panel hl
  refine ⟨?_,?_,?_⟩
  · rw [←hh.start,hf.agree _ le_rfl hl,projection_start]
  · rw [←hh.stop,hf.agree _ hh.range.1 (by omega),projection_stop,Nat.sub_add_cancel (by omega)]
  intro t ht hu
  have he := hh.high _ ht hu
  rw [hf.agree _ ht (by omega)] at he
  exact he

end GoodRow

end Scene
end SAP.Quantitative.Saturation
