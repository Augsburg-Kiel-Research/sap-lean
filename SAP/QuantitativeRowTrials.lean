/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSurvivors

@[expose] public section

/-!
# The low-tall-profit conclusion for a fixed choice of rows

The finite menu needs no knowledge of the surviving comparison or
its real addresses. All returned solutions are rational packings.
-/
namespace SAP.Quantitative.Rows
open Finset Cells

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  {X : Instance ι} {m : ℕ} (T : Schedule X m)
  (rows : Answer ι) (all : Finset ι)

def menu (k : ℕ) :=
  spineTrial X rows all ::
  Bands.recover T rows (withLeaves X rows true) ::
  Bands.recover T rows (withLeaves X rows false) ::
  (List.range (2*k)).map (fun p => Bands.recover T rows (Phase.trial X rows k p))

def trials := menu T rows all (2^27)

def pick := X.best (trials T rows all)

theorem menu_length (k : ℕ) : (menu T rows all k).length = 2*k+3 := by
  simp only [menu,List.length_cons,List.length_map,List.length_range]

variable {rows all}

theorem menu_valid (hr : Flush X rows) (hd : Disjoint rows.tasks all) {k : ℕ} (hk : 0 < k) :
    ∀ a ∈ menu T rows all k, X.Valid a := by
  intro a ha
  simp only [menu,List.mem_cons,List.mem_map] at ha
  rcases ha with rfl | rfl | rfl | ⟨p,_,rfl⟩
  · exact spineTrial_valid hr hd
  · exact (Bands.recover_spec T rows _ (hr.withLeaves_valid true)).1
  · exact (Bands.recover_spec T rows _ (hr.withLeaves_valid false)).1
  · exact (Bands.recover_spec T rows _ (Phase.valid hr hk p)).1

theorem pick_valid (hr : Flush X rows) (hd : Disjoint rows.tasks all) : X.Valid (pick T rows all) :=
  X.best_valid (menu_valid T hr hd (k := 2^27) (by positivity))

theorem menu_items (rows : Answer ι) (all : Finset ι) (k : ℕ) :
    spineTrial X rows all ∈ menu T rows all k ∧
    (∀ c : Bool, Bands.recover T rows (withLeaves X rows c) ∈ menu T rows all k) ∧
    (∀ p ∈ range (2*k), Bands.recover T rows (Phase.trial X rows k p) ∈ menu T rows all k) := by
  refine ⟨List.mem_cons_self,?_,?_⟩
  · intro c
    cases c
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro p hp
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨p,List.mem_range.mpr (mem_range.mp hp),rfl⟩)))

namespace Survivors

variable {s : Finset ι} {q : Mass} {scale : ℝ} {y : ι → ℝ}
  (h : Survivors X rows all s q scale y)

include h in
theorem dominates {a : Answer ι} (ha : a ∈ trials T rows all) :
    scale*(X.value a.tasks:ℝ) ≤ scale*(X.value (pick T rows all).tasks:ℝ) :=
  mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (X.le_best ha)) h.nonneg

theorem scores :
    let v := scale*(X.value (pick T rows all).tasks:ℝ)
    h.data.shiftScore ≤ v ∧ h.data.leafScore ≤ v ∧
      ∀ j ∈ range 7, h.data.blockScore j ≤ v := by
  obtain ⟨p,hp,hs⟩ := h.shift_trial T
  obtain ⟨c,hl⟩ := h.leaf_trial T
  obtain ⟨hm,hc,hq⟩ := menu_items T rows all (2^27)
  exact ⟨hs.trans (h.dominates T (hq p hp)),hl.trans (h.dominates T (hc c)),fun j hj =>
    (h.blocks j hj).trans (h.dominates T hm)⟩

include h in
theorem gain (hn : q.Near) (hh : q.H ≤ 1/2^32) :
    2+b < scale*(X.value (pick T rows all).tasks:ℝ) := by
  obtain ⟨hs,hl,hb⟩ := h.scores T
  rcases h.data.gain hn hh with hg|hg|⟨j,hj,hg⟩
  · exact hg.trans_le hs
  · exact hg.trans_le hl
  · exact hg.trans_le (hb j hj)

theorem covers {comparison : Finset ι} {outputs : List (Answer ι)}
    (norm : scale*(X.value comparison:ℝ) = 3)
    (dom : ∃ a ∈ outputs, X.value (pick T rows all).tasks ≤ X.value a.tasks) :
    Covers X comparison outputs h.data.shiftScore ∧
      Covers X comparison outputs h.data.leafScore ∧
      ∀ j ∈ range 7, Covers X comparison outputs (h.data.blockScore j) := by
  obtain ⟨a,ha,hv⟩ := dom
  have above (z : ℝ) (hz : z ≤ scale*(X.value (pick T rows all).tasks:ℝ)) :
      Covers X comparison outputs z := by
    refine ⟨a,ha,?_⟩
    have he : z - 2^16*f ≤ scale*(X.value a.tasks:ℝ) :=
      (sub_le_self _ (by unfold f; positivity : (0:ℝ) ≤ 2^16*f)).trans
        (hz.trans (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hv) h.nonneg))
    have ht := mul_le_mul_of_nonneg_right he
      (Rat.cast_nonneg.mpr (X.value_nonneg comparison) : (0:ℝ) ≤ X.value comparison)
    rwa [mul_right_comm scale,norm] at ht
  obtain ⟨hs,hl,hb⟩ := h.scores T
  exact ⟨above _ hs,above _ hl,fun j hj => above _ (hb j hj)⟩

end Survivors
end SAP.Quantitative.Rows
