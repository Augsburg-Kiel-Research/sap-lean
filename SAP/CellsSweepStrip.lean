/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepAccept

@[expose] public section

/-! Matching adjoining cuts propagates each label along its entire interval within the window. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable {M : Menu ι} {d : TallTag ι} {e : Frame ι} {f z : Crossing ι}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ} {x : ℚ}

variable {q : ℕ → Frame ι} {s : ℕ} {v : FloorTag ι}


structure Strip (T : Schedule X m) (R : ℚ) (M : Menu ι) (q : ℕ → Frame ι) (l u : ℕ) : Prop where
  dated : ∀ t, l ≤ t → t ≤ u → (q t).t = t
  checked : ∀ t, l ≤ t → t ≤ u → (q t).Valid T R M
  link : ∀ t, l ≤ t → t < u → (q t).dst T = (q (t+1)).src T

namespace Strip
variable (h : Strip T R M q l u)

include h

theorem next_tall (hl : l ≤ t) (hu : t < u) (hd : d ∈ (q t).tall) (ht : t < T.last d.id) :
    d ∈ (q (t+1)).tall := by
  have hh : d ∈ ((q t).dst T).tall := mem_filter.mpr ⟨hd,(h.dated _ hl hu.le).trans_lt ht⟩
  rw [h.link _ hl hu] at hh
  exact (mem_filter.mp hh).1

theorem prev_tall (hl : l ≤ t) (hu : t < u) (hd : d ∈ (q (t+1)).tall) (ht : T.first d.id ≤ t) :
    d ∈ (q t).tall := by
  have hh : d ∈ ((q (t+1)).src T).tall := mem_filter.mpr
    ⟨hd,(show T.first d.id < t+1 from ht.trans_lt (Nat.lt_succ_self _)).trans_eq
      (h.dated _ (by omega) hu).symm⟩
  rw [← h.link _ hl hu] at hh
  exact (mem_filter.mp hh).1

theorem next_floor (hl : l ≤ t) (hu : t < u) (hf : f ∈ (q t).floor) (ht : t+1 < f.tag.death) :
    ∃ z ∈ (q (t+1)).floor, z.tag = f.tag ∧ z.before = f.after := by
  have hh : f.dst ∈ ((q t).dst T).floor := mem_image.mpr
    ⟨_,mem_filter.mpr ⟨hf,by rw [h.dated _ hl hu.le]; exact ht⟩,rfl⟩
  rw [h.link _ hl hu] at hh
  obtain ⟨z,hz,he⟩ := mem_image.mp hh
  exact ⟨z,(mem_filter.mp hz).1,congrArg Ongoing.tag he,congrArg Ongoing.state he⟩

theorem prev_floor (hl : l ≤ t) (hu : t < u) (hf : f ∈ (q (t+1)).floor) (ht : f.tag.birth ≤ t) :
    ∃ z ∈ (q t).floor, z.tag = f.tag ∧ z.after = f.before := by
  have hh : f.src ∈ ((q (t+1)).src T).floor := mem_image.mpr
    ⟨_,mem_filter.mpr ⟨hf,by rw [h.dated _ (by omega) hu]; omega⟩,rfl⟩
  rw [← h.link _ hl hu] at hh
  obtain ⟨z,hz,he⟩ := mem_image.mp hh
  exact ⟨z,(mem_filter.mp hz).1,congrArg Ongoing.tag he,congrArg Ongoing.state he⟩

theorem tall (hl : l ≤ t) (hu : t ≤ u) (hd : d ∈ (q t).tall)
    (hs : l ≤ s) (hs' : s ≤ u) (hh : Here T d.id s) : d ∈ (q s).tall := by
  rcases le_total t s with he|he
  · have aux : ∀ i, t ≤ i → i ≤ s → d ∈ (q i).tall := by
      intro i hi
      induction i,hi using Nat.le_induction with
      | base => exact fun _ => hd
      | succ i hi ih =>
        intro h'
        exact h.next_tall (hl.trans hi) (h'.trans hs') (ih (by omega)) (h'.trans hh.2)
    exact aux _ he le_rfl
  have aux : ∀ i, s ≤ i → i ≤ t → d ∈ (q i).tall := by
    intro i hi hi'
    induction hi' using Nat.decreasingInduction with
    | self => exact hd
    | of_succ i hi' ih =>
      exact h.prev_tall (hs.trans hi) (hi'.trans_le hu) (ih (by omega)) (hh.1.trans hi)
  exact aux _ le_rfl he

theorem floor (hl : l ≤ t) (hu : t ≤ u) (hf : f ∈ (q t).floor)
    (hs : l ≤ s) (hs' : s ≤ u) (hb : f.tag.birth ≤ s) (hd : s < f.tag.death) :
    ∃ z ∈ (q s).floor, z.tag = f.tag := by
  rcases le_total t s with he|he
  · have aux : ∀ i, t ≤ i → i ≤ s → ∃ z ∈ (q i).floor, z.tag = f.tag := by
      intro i hi
      induction i,hi using Nat.le_induction with
      | base => exact fun _ => ⟨f,hf,rfl⟩
      | succ i hi ih =>
        intro h'
        obtain ⟨z,hz,hz'⟩ := ih (by omega)
        obtain ⟨v,hv,hv',_⟩ := h.next_floor (hl.trans hi) (h'.trans hs') hz
          (by rw [hz']; omega)
        exact ⟨v,hv,hv'.trans hz'⟩
    exact aux _ he le_rfl
  have aux : ∀ i, s ≤ i → i ≤ t → ∃ z ∈ (q i).floor, z.tag = f.tag := by
    intro i hi hi'
    induction hi' using Nat.decreasingInduction with
    | self => exact ⟨f,hf,rfl⟩
    | of_succ i hi' ih =>
      obtain ⟨z,hz,hz'⟩ := ih (by omega)
      obtain ⟨v,hv,hv',_⟩ := h.prev_floor (hs.trans hi) (hi'.trans_le hu) hz
        (by rw [hz']; omega)
      exact ⟨v,hv,hv'.trans hz'⟩
  exact aux _ le_rfl he

end Strip

end Scene
end SAP.Quantitative.Saturation
