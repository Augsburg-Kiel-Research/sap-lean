/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ContactBands
public import SAP.Witness

@[expose] public section

/-! Apply the contact theorem on each side of the comparison. Deletion
is required only on the two small-task families, never on a tall task. -/
namespace SAP.Contact
open Finset
variable {ι : Type} [DecidableEq ι] (P : Classes ι) (y : ι → ℝ)

noncomputable def low := P.J.filter fun i => P.lower y i ≤ (P.room i:ℝ)
noncomputable def high := P.J.filter fun i => ¬ P.lower y i ≤ (P.room i:ℝ)
def large := P.H ∪ P.M

structure Narrow (X : Instance ι) (s : Finset ι) (y : ι → ℝ) (r τ : ℚ)
    (u : Finset ι) : Prop where
  sub : u ⊆ s
  near : ∀ i ∈ u, y i+X.height i ≤ r
  tight : ∀ i ∈ u, (τ:ℝ)*(y i+X.height i) ≤ X.height i

variable {P y}

omit [DecidableEq ι] in
theorem sides (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) (ht : 0 < P.τ) :
    Narrow P.X P.s y P.r P.τ (low P y) ∧
    Narrow P.X P.s (reflect P.X y) P.r P.τ (high P y) := by
  have limits {i : ι} (hi : i ∈ P.J) {b : ℝ} (hb : b + P.X.height i ≤ P.room i) :
      b + P.X.height i ≤ P.r ∧ (P.τ:ℝ)*(b+P.X.height i) ≤ P.X.height i := by
    obtain ⟨hn,hj⟩ := mem_filter.mp hi
    have hu := Rat.cast_le (K := ℝ) |>.mpr (Classes.room_bounds hy hn).2
    have h : (P.τ:ℝ)*P.room i < P.X.height i := by exact_mod_cast hj
    exact ⟨hb.trans hu,(mul_le_mul_of_nonneg_left hb (Rat.cast_nonneg.mpr ht.le)).trans h.le⟩
  have sub {i : ι} (hi : i ∈ P.J) : i ∈ P.s :=
    (Classes.mem_rest (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).1).1
  have top (i : ι) (hi : i ∈ high P y) :
      reflect P.X y i + P.X.height i ≤ P.room i := by
    obtain ⟨hj,hl⟩ := mem_filter.mp hi
    have hu := ((Classes.fixed_side hy hr (mem_filter.mp hj).1).resolve_left
      (fun h => hl h.1)).1
    unfold Classes.upper at hu
    unfold reflect
    linarith
  exact ⟨⟨fun _ hi => sub (mem_filter.mp hi).1,
    fun _ hi => (limits (mem_filter.mp hi).1 (mem_filter.mp hi).2).1,
    fun _ hi => (limits (mem_filter.mp hi).1 (mem_filter.mp hi).2).2⟩,
    ⟨fun _ hi => sub (mem_filter.mp hi).1,
    fun i hi => (limits (mem_filter.mp hi).1 (top i hi)).1,
    fun i hi => (limits (mem_filter.mp hi).1 (top i hi)).2⟩⟩

theorem large_spec (hd : P.d + P.r ≤ P.X.capacity) :
    large P ⊆ P.s ∧ (∀ i ∈ large P, P.d ≤ P.X.height i) ∧
      P.X.value (large P) = P.X.value P.H + P.X.value P.M := by
  refine ⟨?_,?_,sum_union (disjoint_left.mpr ?_)⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact (Classes.mem_tall h).1
    · exact (Classes.mem_rest (mem_filter.mp h).1).1
  · intro i hi
    rcases mem_union.mp hi with h|h
    · have h' := (Classes.mem_tall h).2
      unfold Classes.residual at h'
      linarith
    · exact (mem_filter.mp h).2
  · intro i h m
    exact Classes.distinct (mem_filter.mp m).1 h rfl

omit [DecidableEq ι] in
theorem small_value (P : Classes ι) (y : ι → ℝ) :
    P.X.value (low P y) + P.X.value (high P y) = P.X.value P.J :=
  sum_filter_add_sum_filter_not _ _ _

theorem apart {i : ι} (hi : i ∈ large P) (hj : i ∈ P.J) : False := by
  have hn := (mem_filter.mp (mem_filter.mp hj).1).1
  rcases mem_union.mp hi with h|h
  · exact Classes.distinct (mem_filter.mp hn).1 h rfl
  · exact (mem_filter.mp hn).2 (mem_filter.mp h).2

end SAP.Contact
