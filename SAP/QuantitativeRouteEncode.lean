/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRouteSearch

@[expose] public section

/-!
# Encoding two simultaneous explicit bodies per slot

Any compatible table of ceiling widths gives a route of exactly the
same reward as the explicit placements. The theorem below allows the
announced widths to be strictly smaller than the available widths.
-/
namespace SAP.Quantitative.Path.Sweep
open Finset Cells
variable {ι : Type} [LinearOrder ι] {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (ok : ι → Bool) (items : Finset (Item ι)) (levels : Finset ℚ)
    (a : Answer ι) (z : ℕ → ℚ)

def Here (i : ι) (t : ℕ) := T.first i ≤ t ∧ t ≤ T.last i
instance (i : ι) (t : ℕ) : Decidable (Here T i t) := by unfold Here; infer_instance

def current (s : Finset ι) (t : ℕ) := s.filter (fun i => Here T i t)

def item (a : Answer ι) (i : ι) : Item ι := toLex (i,a.addr i)

def frame (t : ℕ) := (current T a.tasks t).image (item a)

def encode (t : ℕ) : Edge ι := toLex (t,toLex (z t,(frame T a t).sort (· ≤ ·)))

def walk := (range m).image (encode T a z)

structure Plan : Prop where
  valid : X.Valid a
  limit : ∀ t < m, z t ∈ levels ∧ 0 ≤ z t ∧ z t ≤ X.capacity
  available : ∀ i ∈ a.tasks, item a i ∈ items
  restricted : ∀ i ∈ a.tasks, ok i = false
  few : ∀ t < m, (current T a.tasks t).card ≤ 2
  clear : ∀ i ∈ a.tasks, ∀ t, Here T i t → a.addr i + X.height i ≤ X.capacity - z t

variable {T ok items levels a z} {t u : ℕ} {x : Item ι}

omit [LinearOrder ι] in
theorem Here.meet {i j : ι} (hi : Here T i t) (hj : Here T j t) : X.Meet i j :=
  (Path.Board.meet_iff T i j).mp ⟨hi.1.trans hj.2,hj.1.trans hi.2⟩

theorem mem_frame :
    x ∈ frame T a t ↔ idOf x ∈ a.tasks ∧ Here T (idOf x) t ∧ addr x = a.addr (idOf x) := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2,rfl⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h₁,h₂⟩,ofLex.injective
      (Prod.ext rfl h₃.symm)⟩

theorem live_encode (T : Schedule X m) (a : Answer ι) (z : ℕ → ℚ) (t : ℕ) :
    live (encode T a z t) = frame T a t := by
  change ((frame T a t).sort (· ≤ ·)).toFinset = _
  ext
  rw [List.mem_toFinset,mem_sort]

theorem join_encode (T : Schedule X m) (a : Answer ι) (z : ℕ → ℚ) (ht : t+1 = u) :
    dst T (encode T a z t) = src T (encode T a z u) := by
  ext x
  simp only [dst,src,mem_filter,live_encode,mem_frame,Here]
  change (_ ∧ t < _) ↔ (_ ∧ _ < u)
  constructor
  · rintro ⟨⟨h₁,⟨h₂,h₃⟩,h₄⟩,h₅⟩
    exact ⟨⟨h₁,⟨by omega,by omega⟩,h₄⟩,by omega⟩
  · rintro ⟨⟨h₁,⟨h₂,h₃⟩,h₄⟩,h₅⟩
    exact ⟨⟨h₁,⟨by omega,by omega⟩,h₄⟩,by omega⟩

namespace Plan
variable (h : Plan T ok items levels a z)
include h

theorem test_encode (ht : t < m) : test T ok (encode T a z t) := by
  refine ⟨ht,(h.limit t ht).2.2,(h.limit t ht).2.1,?_,?_⟩
  · intro x hx
    rw [live_encode] at hx
    obtain ⟨hi,hc,he⟩ := mem_frame.mp hx
    rw [he]
    exact ⟨h.restricted _ hi,hc.1,hc.2,Rat.cast_nonneg.mp (h.valid.bottom _ hi),h.clear _ hi t hc⟩
  · intro x hx y hy ne
    rw [live_encode] at hx hy
    obtain ⟨hi,hc,he⟩ := mem_frame.mp hx
    obtain ⟨hj,hd,hf⟩ := mem_frame.mp hy
    have hn : idOf x ≠ idOf y := fun eq => ne (ofLex.injective (Prod.ext eq
      (he.trans ((congrArg a.addr eq).trans hf.symm))))
    rw [he,hf]
    have hs := h.valid.sep _ hi _ hj hn (hc.meet hd)
    rw [← Rat.cast_add,← Rat.cast_add,Rat.cast_le,Rat.cast_le] at hs
    exact ⟨hn,hs⟩

theorem mem_edges (ht : t < m) : encode T a z t ∈ edges T ok items levels := by
  have hs : frame T a t ⊆ items := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h.available _ (mem_filter.mp hi).1
  have hc : (frame T a t).card ≤ 2 := card_image_le.trans (h.few _ ht)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(t,z t,(frame T a t).sort (· ≤ ·)),
    mem_product.mpr ⟨mem_range.mpr ht,mem_product.mpr ⟨(h.limit t ht).1,
      mem_records _ hs hc⟩⟩,rfl⟩,h.test_encode ht⟩

theorem route : (board T ok items levels).Route (walk T a z) := by
  constructor
  · intro e he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact h.mem_edges (mem_range.mp ht)
  · intro e he f hf ht
    obtain ⟨t,_,rfl⟩ := mem_image.mp he
    obtain ⟨u,_,rfl⟩ := mem_image.mp hf
    exact congrArg (encode T a z) ht
  · rw [walk,image_image]; exact image_id
  · intro e he f hf ht
    obtain ⟨t,_,rfl⟩ := mem_image.mp he
    obtain ⟨u,_,rfl⟩ := mem_image.mp hf
    exact join_encode T a z ht

theorem value : (walk T a z).sum (reward T) = X.value a.tasks := by
  rw [← explicit_reward h.route]
  apply congrArg X.value
  ext i
  constructor
  · intro hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp he
    rw [live_encode] at hx
    exact (mem_frame.mp hx).1
  · intro hi
    have ht := (T.length i).trans_lt (T.ends i)
    refine mem_image.mpr ⟨item a i,mem_biUnion.mpr
      ⟨_,mem_image_of_mem (encode T a z) (mem_range.mpr ht),?_⟩,rfl⟩
    rw [live_encode]
    exact mem_frame.mpr ⟨hi,⟨le_rfl,T.length _⟩,rfl⟩

end Plan
end SAP.Quantitative.Path.Sweep
