/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Mixed

@[expose] public section

/-! Discretize the medium rectangles and preserve the cells used by
small tasks. All candidate lists are computed independently of the
comparison packing. -/
namespace SAP.Slit
open Finset Cells Explicit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    {s : Finset ι} {y : ι → ℝ} {η d v r : ℚ} {m q : ℕ}

def boundaries (r v : ℚ) (m : ℕ) :=
  0 :: (List.finRange m).map (fun c => edge r v c + v)

def eligible (X : Instance ι) (d : ℚ) (ids : List ι) :=
  (ids.filter (fun i => decide (d ≤ X.height i))).map X.height

def menu (X : Instance ι) (r v d : ℚ) (m q : ℕ) (ids : List ι) :=
  grid (boundaries r v m) (eligible X d ids) q

omit [Fintype ι] [DecidableEq ι] in
theorem menu_length (ids : List ι) :
    (menu X r v d m q ids).length ≤ (m+1)*(ids.length+1)^q := by
  rw [menu,grid_length,boundaries,List.length_cons,List.length_map,List.length_finRange,
    eligible,List.length_map]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (List.length_filter_le _ _)) _)

def med (X : Instance ι) (d : ℚ) (s : Finset ι) := s.filter (fun i => d ≤ X.height i)
def tiny (X : Instance ι) (d : ℚ) (s : Finset ι) := s.filter (fun i => ¬d ≤ X.height i)

structure Central (X : Instance ι) (s : Finset ι) (y : ι → ℝ) (r v d : ℚ) : Prop where
  fits : X.Fits s y
  inside : ∀ i ∈ s, (r:ℝ) ≤ y i ∧ y i + X.height i ≤ X.capacity - (r:ℝ)
  apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X.Meet i j →
    y i + X.height i + gap X d v i j ≤ y j ∨ y j + X.height j + gap X d v j i ≤ y i

omit [Fintype ι] [DecidableEq ι] in
theorem Central.protect (h : Central X s y r v d) {i j : ι} (hi : i ∈ tiny X d s)
    (hj : j ∈ med X d s) (hm : X.Meet i j) {b : ℚ}
    (hl : (b:ℝ) ≤ y i) (hu : y i < (b:ℝ)+v) :
    (b:ℝ)+v ≤ y j ∨ y j + X.height j ≤ b := by
  obtain ⟨hi',hi''⟩ := mem_filter.mp hi
  obtain ⟨hj',hj''⟩ := mem_filter.mp hj
  have ne : i ≠ j := by rintro rfl; contradiction
  have hs : ¬(d:ℝ) ≤ X.height i := by exact_mod_cast hi''
  have ht : (d:ℝ) ≤ X.height j := by exact_mod_cast hj''
  have sep := h.apart i hi' j hj' ne hm
  simp only [gap,hs,ht] at sep
  norm_num at sep
  rcases sep with h' | h'
  · left; linarith [X.height_pos i]
  · right; linarith

omit [Fintype ι] [DecidableEq ι] in
theorem Central.explicit (h : Central X s y r v d) (ids : List ι) (all : ∀ i, i ∈ ids)
    (hd : 0 < d) (hq : X.capacity ≤ q*d) (hr : 0 ≤ r) (hv : 0 < v) (m : ℕ) :
    ∃ a : Answer ι, X.Valid a ∧ a.tasks = med X d s ∧
      (∀ j ∈ a.tasks, a.addr j ∈ menu X r v d m q ids) ∧
      ∀ i ∈ tiny X d s, ∀ c : Fin m, (edge r v c:ℝ) ≤ y i →
        y i < (edge r v c:ℝ) + v → Free X (edge r v) (fun _ => v) a i c := by
  have hb (b : ℚ) (h' : b ∈ boundaries r v m) : 0 ≤ b := by
    rcases List.mem_cons.mp h' with rfl | he
    · exact le_rfl
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
    unfold edge
    positivity
  have hh (u : ℚ) (hu : u ∈ eligible X d ids) : d ≤ u := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hs (i : ι) (hi : i ∈ med X d s) : X.height i ∈ eligible X d ids :=
    List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨all i,decide_eq_true (mem_filter.mp hi).2⟩,rfl⟩
  obtain ⟨z,hz,hm,_⟩ := compress (h.fits.restrict (filter_subset _ _))
    (List.mem_cons_self (a := (0:ℚ)) (l := (List.finRange m).map (fun c => edge r v c + v)))
    hb hd hh hq hs
  refine ⟨⟨med X d s,z⟩,hz,rfl,fun j hj => (hm j hj).1,?_⟩
  intro i hi c hl hu
  refine ⟨fun hj => (mem_filter.mp hi).2 (mem_filter.mp hj).2,?_⟩
  intro j hj meet
  rcases h.protect hi hj meet hl hu with below | above
  · left
    refine (hm j hj).2.2 _ (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨c,by simp,rfl⟩)) ?_
    rwa [Rat.cast_add]
  · right
    have e : (z j:ℝ) + X.height j ≤ edge r v c :=
      (add_le_add_left (hm j hj).2.1 _).trans above
    exact_mod_cast e

theorem Central.comparison (h : Central X s y r v d) (ids : List ι) (all : ∀ i, i ∈ ids)
    (hd : 0 < d) (hq : X.capacity ≤ q*d) (hr : 0 ≤ r) (hv : 0 < v) (hm : 0 < m)
    (hc : 2*r + m*v = X.capacity) (he : 0 < η) (he' : η ≤ 1/32)
    (hh : ∀ i ∈ tiny X d s, X.height i ≤ delta η*v) :
    ∃ (a : Answer ι) (x : ι → Fin m → ℚ), X.Valid a ∧ a.tasks = med X d s ∧
      (∀ j ∈ a.tasks, a.addr j ∈ menu X r v d m q ids) ∧
      Fractional X (fun _ => v) η x ∧
      (∀ i c, 0 < x i c → Free X (edge r v) (fun _ => v) a i c) ∧
      fractionalValue X x = (1-η)*X.value (tiny X d s) := by
  obtain ⟨a,ha,ht,hl,hf⟩ := h.explicit ids all hd hq hr hv m
  have ex (i : ι) : ∃ c : Fin m, i ∈ tiny X d s →
      (edge r v c:ℝ) ≤ y i ∧ y i < (edge r v c:ℝ)+v := by
    by_cases hi : i ∈ tiny X d s
    · obtain ⟨hb,hu⟩ := h.inside i (mem_filter.mp hi).1
      obtain ⟨c,hc'⟩ := locate hv hc hb (by linarith [X.height_pos i])
      exact ⟨c,fun _ => hc'⟩
    · exact ⟨⟨0,hm⟩,fun e => (hi e).elim⟩
  obtain ⟨c,hc'⟩ := Classical.skolem.mp ex
  have sub : tiny X d s ⊆ s := filter_subset _ _
  refine ⟨a,_,ha,ht,hl,slices_valid (h.fits.restrict sub) c hv he he' hh hc',?_,slices_value c⟩
  intro i j hij
  unfold slices at hij
  split at hij
  next h' =>
    obtain ⟨hi,rfl⟩ := h'
    exact hf i hi _ (hc' i hi).1 (hc' i hi).2
  next => exact (lt_irrefl _ hij).elim

end SAP.Slit
