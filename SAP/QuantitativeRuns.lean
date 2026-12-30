/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeUniform

@[expose] public section

/-!
# Detecting constant runs without the comparison

If every intersecting row task encloses the lifetime of a task, the set
of blockers is constant. Such tasks can be grouped by the two endpoints
of their free interval. Different groups never overlap in time.
-/
namespace SAP.Quantitative.Rows.Runs
open Finset Cells Windows

variable {ι : Type} [LinearOrder ι]
    (X : Instance ι) (rows : Answer ι) (all : Finset ι)

def Fixed (i : ι) := ∀ j ∈ rows.tasks, X.Meet i j → Encloses X j i

instance (i : ι) : Decidable (Fixed X rows i) := by unfold Fixed; infer_instance

def key (i : ι) := (lower X rows i,upper X rows i)

def eligible := all.filter (Fixed X rows)

def group (z : ℚ × ℚ) := (eligible X rows all).filter (fun i => key X rows i = z)

variable {X rows all} {i j : ι}

theorem fixed_of_pair (h : ConstantPair X rows i) : Fixed X rows i := by
  obtain ⟨k,l,_,he⟩ := h
  intro j hj hm
  obtain ⟨t,ai,aj⟩ := X.meet_iff.mp hm
  have ha (u : ℚ) (hi : X.Active i u) : X.Active j u := by
    have hu : j ∈ live X rows u := by
      rw [he u hi,← he t ai]
      exact mem_filter.mpr ⟨hj,aj⟩
    exact (mem_filter.mp hu).2
  exact ⟨(ha _ (X.active_start i)).1,le_of_not_gt fun h' =>
    lt_irrefl _ (ha _ ⟨hm.1.le,h'⟩).2⟩

omit [LinearOrder ι] in
theorem blockers (hi : Fixed X rows i) (hj : Fixed X rows j) (hm : X.Meet i j)
    (k : ι) (hk : k ∈ rows.tasks) : X.Meet i k ↔ X.Meet j k := by
  obtain ⟨_,ai,aj⟩ := X.meet_iff.mp hm
  exact ⟨fun h => X.meet_of_active aj ((hi k hk h).active ai),
    fun h => X.meet_of_active ai ((hj k hk h).active aj)⟩

omit [LinearOrder ι] in
theorem equal_key (hi : Fixed X rows i) (hj : Fixed X rows j) (hm : X.Meet i j) :
    key X rows i = key X rows j := by
  have same (p : ι → Prop) [DecidablePred p] :
      rows.tasks.filter (fun k => X.Meet i k ∧ p k) =
        rows.tasks.filter (fun k => X.Meet j k ∧ p k) :=
    filter_congr fun k hk => and_congr_left' (blockers hi hj hm k hk)
  unfold key lower upper
  simp only [same (fun k => rows.addr k = 0),same (fun k => rows.addr k ≠ 0)]

variable [Fintype ι] {m : ℕ} (T : Schedule X m)

def step (rows : Answer ι) (all : Finset ι) (z : ℚ × ℚ) :=
  if h : 0 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ X.capacity then
    Uniform.solve T ⟨z.1,z.2-z.1,sub_pos.mpr h.2.1,h.1,by linarith only [h.2.2]⟩
      (group X rows all z)
  else Instance.skip

theorem step_spec (rows : Answer ι) (all : Finset ι) (z : ℚ × ℚ) :
    let a := step T rows all z
    a.tasks ⊆ group X rows all z ∧ InWindows X (lower X rows) (upper X rows)
      a.tasks (fun i => (a.addr i:ℝ)) := by
  unfold step
  split
  next h =>
    let p : Uniform.Slot X.capacity :=
      ⟨z.1,z.2-z.1,sub_pos.mpr h.2.1,h.1,by linarith only [h.2.2]⟩
    obtain ⟨hv,hs,hb⟩ := Uniform.solve_legal T p (group X rows all z)
    refine ⟨hs,hv,?_⟩
    intro i hi
    have eq := (mem_filter.mp (hs hi)).2
    have he := hb i hi
    have hl : lower X rows i = z.1 := congrArg Prod.fst eq
    have hu : upper X rows i = z.2 := congrArg Prod.snd eq
    rw [hl,hu,← Rat.cast_add,Rat.cast_le,Rat.cast_le]
    exact ⟨he.1,he.2.trans_eq (add_sub_cancel _ _)⟩
  next =>
    exact ⟨empty_subset _,X.skip_valid,by simp [Instance.skip]⟩

theorem step_bound {s : Finset ι} {y : ι → ℝ} {z : ℚ × ℚ}
    (hs : s ⊆ group X rows all z)
    (hy : InWindows X (lower X rows) (upper X rows) s y) :
    X.value s ≤ 3*X.value (step T rows all z).tasks := by
  by_cases hn : s.Nonempty
  · have range (i : ι) (hi : i ∈ s) :
        (z.1:ℝ) ≤ y i ∧ y i + X.height i ≤ z.2 := by
      simpa only [← (mem_filter.mp (hs hi)).2,key] using hy.range i hi
    obtain ⟨i,hi⟩ := hn
    obtain ⟨hl,hu⟩ := range i hi
    have had : 0 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ X.capacity := by
      have hh : z.1 < z.2 := Rat.cast_lt (K := ℝ) |>.mp
        (by linarith only [hl,hu,X.height_pos i])
      refine ⟨?_,hh,?_⟩ <;> rw [← (mem_filter.mp (hs hi)).2] <;>
        first | exact (limits X rows i).1 | exact (limits X rows i).2
    rw [step,dite_eq_left had]
    apply Uniform.solve_bound (y := y)
    refine ⟨hy.fits,hs,?_⟩
    intro j hj
    simpa only [add_sub_cancel] using range j hj
  · rw [not_nonempty_iff_eq_empty.mp hn]
    rw [show X.value ∅ = 0 from sum_empty]
    exact mul_nonneg (by norm_num) (X.value_nonneg _)

attribute [local irreducible] step

def gather (rows : Answer ι) (all : Finset ι) : Answer ι :=
  ⟨((eligible X rows all).image (key X rows)).biUnion (fun z => (step T rows all z).tasks),
    fun i => (step T rows all (key X rows i)).addr i⟩

def solve (rows : Answer ι) (all : Finset ι) := join rows (gather T rows all)

theorem gather_mem (hi : i ∈ (gather T rows all).tasks) :
    i ∈ eligible X rows all ∧ i ∈ (step T rows all (key X rows i)).tasks := by
  obtain ⟨z,_,hc⟩ := mem_biUnion.mp hi
  obtain ⟨hi',he⟩ := mem_filter.mp ((step_spec T rows all z).1 hc)
  exact ⟨hi',by rwa [he]⟩

theorem gather_spec (rows : Answer ι) (all : Finset ι) :
    let a := gather T rows all
    a.tasks ⊆ all ∧ InWindows X (lower X rows) (upper X rows)
      a.tasks (fun i => (a.addr i:ℝ)) := by
  refine ⟨fun _ hi => (mem_filter.mp (gather_mem T hi).1).1,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    exact (step_spec T rows all _).2.fits.bottom i (gather_mem T hi).2
  · intro i hi
    exact (step_spec T rows all _).2.fits.top i (gather_mem T hi).2
  · intro i hi j hj ne hm
    obtain ⟨hi',hmi⟩ := gather_mem T hi
    obtain ⟨hj',hmj⟩ := gather_mem T hj
    have eq := equal_key (mem_filter.mp hi').2 (mem_filter.mp hj').2 hm
    rw [eq] at hmi
    simp only [gather,eq]
    exact (step_spec T rows all _).2.fits.sep i hmi j hmj ne hm
  · intro i hi
    exact (step_spec T rows all _).2.range i (gather_mem T hi).2

theorem solve_spec (hr : X.Valid rows) (hd : Disjoint rows.tasks all) :
    X.Valid (solve T rows all) ∧ X.value (solve T rows all).tasks =
      X.value rows.tasks + X.value (gather T rows all).tasks :=
  merge hr (gather_spec T rows all).2 (hd.mono_right (gather_spec T rows all).1)

theorem gather_value (rows : Answer ι) (all : Finset ι) :
    X.value (gather T rows all).tasks = ∑ z ∈ (eligible X rows all).image (key X rows),
      X.value (step T rows all z).tasks := by
  apply sum_biUnion
  intro z _ w _ ne
  exact disjoint_left.mpr fun _ hi hj => ne
    (((mem_filter.mp ((step_spec T rows all z).1 hi)).2).symm.trans
      (mem_filter.mp ((step_spec T rows all w).1 hj)).2)

theorem solve_bound {s : Finset ι} {y : ι → ℝ}
    (hr : Flush X rows) (hd : Disjoint rows.tasks all)
    (hs : s ⊆ all) (hy : X.Fits s y)
    (sep : ∀ i ∈ s, ∀ j ∈ rows.tasks, i ≠ j → X.Meet i j →
      (rows.addr j : ℝ) + X.height j ≤ y i ∨ y i + X.height i ≤ rows.addr j)
    (hp : ∀ i ∈ s, ConstantPair X rows i) :
    X.value rows.tasks + X.value s/3 ≤ X.value (solve T rows all).tasks := by
  rw [(solve_spec T hr.valid hd).2,gather_value]
  apply add_le_add_right
  have hw := comparison_windows hr hd hs hy sep
  have sub : s ⊆ eligible X rows all := fun i hi => mem_filter.mpr ⟨hs hi,fixed_of_pair (hp i hi)⟩
  have he : X.value s = ∑ z ∈ (eligible X rows all).image (key X rows),
      X.value (s.filter (fun i => key X rows i = z)) :=
    (sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem (key X rows) (sub hi)) X.profit).symm
  rw [he,div_le_iff₀ (by norm_num),mul_comm,mul_sum]
  apply sum_le_sum
  intro z _
  apply step_bound T (filter_subset_filter _ sub) (y := y)
  exact ⟨hw.fits.restrict (filter_subset _ _),fun i hi => hw.range i (mem_filter.mp hi).1⟩

end SAP.Quantitative.Rows.Runs
