/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceRead

@[expose] public section

/-! Reconstruction and profit accounting for a full table entry. -/
namespace SAP.Quantitative.Price.Layer
open Cells Finset
open Position.Layer (Mark weave)
open Tiny.Layer (Table room contained)

variable {ι : Type} {X : Instance ι} {m : ℕ}
    [DecidableEq ι] [Fintype ι]

section
variable {T : Schedule X m} {r p : ℚ} {t : ℕ}
    {l u : ℕ} {H : Table ι} {b : Output ι t} (h : OK T r p t l u H b)

def occupied (b : Output ι t) := Cells.assigned b.bundle ∪ Cells.assigned b.cell

include h in
theorem ticket (hp : 0 < p) (i : ι) (hi : i ∈ occupied b) :
    ∃ v, Ticket T r p t l u H b.route i (addr p X b i) v := by
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨v,hv⟩ := (assigned_iff _ _).mp hi
    exact ⟨_,bundle_ticket h hp hv⟩
  · obtain ⟨c,hc⟩ := (assigned_iff _ _).mp hi
    exact ⟨_,cell_ticket h hc⟩

include h in
theorem legal_read (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity) :
    X.Fits (occupied b) (fun i => (addr p X b i:ℝ)) ∧
    X.value (occupied b) = X.value (Cells.assigned b.bundle) + X.value (Cells.assigned b.cell) := by
  have hb (i : ι) (hi : i ∈ occupied b) :
      0 ≤ addr p X b i ∧ addr p X b i + X.height i ≤ X.capacity := by
    obtain ⟨_,hw⟩ := ticket h hp i hi
    exact ⟨(hw.bounds hp hr).1,(hw.bounds hp hr).2.1⟩
  refine ⟨⟨fun i hi => Rat.cast_nonneg.mpr (hb _ hi).1,
    fun i hi => by exact_mod_cast (hb _ hi).2,?_⟩,?_⟩
  · intro i hi j hj ne hm
    rcases mem_union.mp hi with hi|hi <;>
      rcases mem_union.mp hj with hj|hj <;>
      obtain ⟨v,hv⟩ := (assigned_iff _ _).mp hi <;>
      obtain ⟨w,hw⟩ := (assigned_iff _ _).mp hj
    · exact_mod_cast bundle_sep h hp hr ne hm hv hw
    · exact_mod_cast (mixed_sep h hp hr (X.meet_symm hm) hw hv).symm
    · exact_mod_cast mixed_sep h hp hr hm hv hw
    · rw [addr,addr,(h.permission i _ hv).2.1,(h.permission j _ hw).2.1]
      exact h.fits.sep i hi j hj ne hm
  · have hd : Disjoint (Cells.assigned b.bundle) (Cells.assigned b.cell) := by
      refine disjoint_left.mpr fun i hi hj => ?_
      obtain ⟨v,hv⟩ := (assigned_iff _ _).mp hi
      obtain ⟨c,hc⟩ := (assigned_iff _ _).mp hj
      exact Option.some_ne_none v (hv.symm.trans (h.permission i c hc).2.1)
    exact sum_union hd

include h in
theorem append_spec (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity) {W : Answer ι}
    (hs : Stack T p l u b.route W) :
    Stored T (margin*p) l u (combine W (occupied b) (addr p X b)) ∧
    X.value (combine W (occupied b) (addr p X b)).tasks =
      X.value W.tasks + X.value (Cells.assigned b.bundle) + X.value (Cells.assigned b.cell) := by
  obtain ⟨hf,hv⟩ := legal_read h hp hr
  have free (i) (hi : i ∈ occupied b) : Free X (addr p X b) X.height W i i := by
    obtain ⟨_,ht⟩ := ticket h hp i hi
    exact ht.free hs h.sequence hp
  obtain ⟨hb,he⟩ := combine_valid (κ := ι) (lo := addr p X b) (w := X.height) hs.valid hf
    (fun i hi => ⟨i,free i hi,le_rfl,le_rfl⟩)
  refine ⟨⟨hb,?_,?_⟩,by rw [he,hv,add_assoc]⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact hs.range i hi
    · obtain ⟨_,ht⟩ := ticket h hp i hi
      exact ht.range.1
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · simpa only [combine,ite_eq_left hi] using hs.safe i hi
    · obtain ⟨_,ht⟩ := ticket h hp i hi
      simpa only [combine,ite_eq_right (free i hi).1] using (ht.bounds hp hr).2.2

end

variable (T : Schedule X m) (r p : ℚ) (t : ℕ)
    (l u : ℕ) (H : Table ι) (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity)

def entry : Answer ι :=
  let b := solve T r p t hp hr l u H
  combine (weave T l u H none b.route) (occupied b) (addr p X b)

theorem entry_spec (hh : Higher T p H) (hl : l ≤ u) (hu : u ≤ m) :
    let b := solve T r p t hp hr l u H
    let P := program T r p t l u H
    Stored T (margin*p) l u (entry T r p t l u H hp hr) ∧
      X.value (entry T r p t l u H hp hr).tasks =
        P.prize none b.route + X.value (Cells.assigned b.bundle) + X.value (Cells.assigned b.cell) := by
  let b := solve T r p t hp hr l u H
  have hv := valid T r p t hp hr l u H
  have hfirst (j : Mark ι) (hj : j ∈ b.route) : l ≤ T.first j.1 :=
    (show fits T r p l u j from of_decide_eq_true (hv.sequence.1 j hj)).1.1
  obtain ⟨hs,hval⟩ := weave_spec T r p t l u H hp hh hu none b.route hl hv.sequence hfirst
  obtain ⟨h,he⟩ := append_spec hv hp hr hs
  rw [hval] at he
  exact ⟨h,he⟩

end SAP.Quantitative.Price.Layer
