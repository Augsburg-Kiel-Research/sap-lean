/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeCommonCut
public import SAP.QuantitativeShifts

@[expose] public section

/-!
# Joining the common-cut trials across disjoint blocks

Within each block the solver sees all eligible input tasks and the
prescribed windows, independently of the comparison. Between different
blocks the time intervals are disjoint.
-/
namespace SAP.Quantitative.Windows

open Finset Shifts

variable {ι : Type} [LinearOrder ι] (X : Instance ι) (release deadline : ι → ℚ)
  (all : Finset ι) (group : ι → ℕ)

def family (k : ℕ) := all.filter (fun i => group i = k)

def part (k : ℕ) := solve X release deadline (family all group k)

def assemble : Answer ι :=
  ⟨(all.image group).biUnion (fun k => (part X release deadline all group k).tasks),
    fun i => (part X release deadline all group (group i)).addr i⟩

variable {X release deadline all group} {s : Finset ι} {y : ι → ℝ} {point : ℕ → ℚ}

structure Partition (X : Instance ι) (release deadline : ι → ℚ) (all : Finset ι)
    (group : ι → ℕ) (point : ℕ → ℚ) : Prop where
  limits : ∀ i ∈ all, 0 ≤ release i ∧ deadline i ≤ X.capacity
  live : ∀ i ∈ all, X.Active i (point (group i))
  separate : ∀ i ∈ all, ∀ j ∈ all, group i ≠ group j → ¬ X.Meet i j

namespace Partition
variable (h : Partition X release deadline all group point)
include h

theorem part_valid (k : ℕ) :
    let a := part X release deadline all group k
    a.tasks ⊆ family all group k ∧ InWindows X release deadline a.tasks (fun i => a.addr i) :=
  solve_valid (fun i hi => h.limits i (mem_filter.mp hi).1)

theorem part_mem {k : ℕ} {i : ι}
    (hi : i ∈ (part X release deadline all group k).tasks) : i ∈ all ∧ group i = k :=
  mem_filter.mp ((h.part_valid k).1 hi)

theorem assembled {i : ι} (hi : i ∈ (assemble X release deadline all group).tasks) :
    i ∈ all ∧ i ∈ (part X release deadline all group (group i)).tasks := by
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hi
  obtain ⟨hi',he⟩ := h.part_mem hk
  exact ⟨hi',by rwa [he]⟩

theorem valid :
    let a := assemble X release deadline all group
    a.tasks ⊆ all ∧ InWindows X release deadline a.tasks (fun i => a.addr i) := by
  refine ⟨fun _ hi => (h.assembled hi).1,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    exact (h.part_valid _).2.fits.bottom i (h.assembled hi).2
  · intro i hi
    exact (h.part_valid _).2.fits.top i (h.assembled hi).2
  · intro i hi j hj ne hm
    obtain ⟨hi',hmi⟩ := h.assembled hi
    obtain ⟨hj',hmj⟩ := h.assembled hj
    have eq : group j = group i := by_contra (fun he => h.separate i hi' j hj' (Ne.symm he) hm)
    rw [eq] at hmj
    simp only [assemble,eq]
    exact (h.part_valid _).2.fits.sep i hmi j hmj ne hm
  · intro i hi
    exact (h.part_valid _).2.range i (h.assembled hi).2

theorem value :
    X.value (assemble X release deadline all group).tasks =
      ∑ k ∈ all.image group, X.value (part X release deadline all group k).tasks := by
  unfold Instance.value
  apply sum_biUnion
  intro k _ l _ ne
  exact disjoint_left.mpr fun _ hi hj => ne ((h.part_mem hi).2.symm.trans (h.part_mem hj).2)

theorem comparison (hy : InWindows X release deadline s y) (hs : s ⊆ all) :
    X.value s ≤ 4 * X.value (assemble X release deadline all group).tasks := by
  have heq : (all.image group).biUnion (family s group) = s := by
    ext i
    rw [mem_biUnion]
    exact ⟨fun ⟨_,_,hi⟩ => (mem_filter.mp hi).1,fun hi =>
      ⟨group i,mem_image_of_mem group (hs hi),mem_filter.mpr ⟨hi,rfl⟩⟩⟩
  have hdis : (↑(all.image group) : Set ℕ).PairwiseDisjoint (family s group) := by
    intro k _ l _ ne
    exact disjoint_left.mpr fun i hi hj => ne
      ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have he : X.value s = ∑ k ∈ all.image group, X.value (family s group k) := by
    unfold Instance.value
    rw [← sum_biUnion hdis,heq]
  rw [h.value,he,mul_sum]
  apply sum_le_sum
  intro k _
  have sub : family s group k ⊆ s := filter_subset _ _
  have hy' : InWindows X release deadline (family s group k) y :=
    ⟨hy.fits.restrict sub, fun i hi => hy.range i (sub hi)⟩
  have live (i : ι) (hi : i ∈ family s group k) : X.Active i (point k) := by
    rw [← (mem_filter.mp hi).2]
    exact h.live i (hs (sub hi))
  exact quarter (fun i hi => h.limits i (mem_filter.mp hi).1) hy' live (filter_subset_filter _ hs)

end Partition

def shifted (X : Instance ι) (release deadline : ι → ℚ) (all : Finset ι)
    (start marks : ι → ℕ) (d shift : ℕ) :=
  assemble X release deadline (chosen all start marks d shift) (block start d shift)

variable {start marks : ι → ℕ} {points : ℕ → ℚ}

omit [LinearOrder ι] in
theorem shift_partition
    (limits : ∀ i ∈ all, 0 ≤ release i ∧ deadline i ≤ X.capacity)
    (h : Marked X all start marks points) (d shift : ℕ) :
    Partition X release deadline (chosen all start marks d shift) (block start d shift)
      (fun k => points (middle d shift k)) :=
  ⟨fun i hi => limits i (mem_filter.mp hi).1,fun _ hi => h.active_middle hi,
   fun _ hi _ hj => h.different hi hj⟩

theorem shift_comparison
    (limits : ∀ i ∈ all, 0 ≤ release i ∧ deadline i ≤ X.capacity)
    (h : Marked X all start marks points) (hy : InWindows X release deadline s y)
    (hs : s ⊆ all) (d shift : ℕ) :
    X.value (chosen s start marks d shift) ≤
      4 * X.value (shifted X release deadline all start marks d shift).tasks := by
  have sub : chosen s start marks d shift ⊆ s := filter_subset _ _
  exact (shift_partition limits h d shift).comparison
    ⟨hy.fits.restrict sub,fun i hi => hy.range i (sub hi)⟩ (filter_subset_filter _ hs)

def shifts (X : Instance ι) (release deadline : ι → ℚ) (all : Finset ι)
    (start marks : ι → ℕ) (j : ℕ) :=
  X.best ((List.range (2*2^j)).map (shifted X release deadline all start marks (2^j)))

omit [LinearOrder ι] in
theorem best_preserves (as : List (Answer ι)) (P : Answer ι → Prop) (h0 : P Instance.skip)
    (h : ∀ a ∈ as, P a) : P (X.best as) := by
  induction as with
  | nil => exact h0
  | cons a as ih =>
    rw [Instance.best, Instance.better]
    split
    · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    · exact h a List.mem_cons_self

theorem shifts_valid
    (limits : ∀ i ∈ all, 0 ≤ release i ∧ deadline i ≤ X.capacity)
    (h : Marked X all start marks points) (j : ℕ) :
    let a := shifts X release deadline all start marks j
    a.tasks ⊆ all ∧ InWindows X release deadline a.tasks (fun i => a.addr i) := by
  apply best_preserves _ (fun a => a.tasks ⊆ all ∧
    InWindows X release deadline a.tasks (fun i => a.addr i))
  · exact ⟨empty_subset _,X.skip_valid,by simp [Instance.skip]⟩
  intro a ha
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hs,hv⟩ := (shift_partition limits h (2^j) u).valid
  exact ⟨hs.trans (filter_subset _ _),hv⟩

omit [LinearOrder ι] in
theorem cast_profit (X : Instance ι) (s : Finset ι) :
    (X.value s : ℝ) = ∑ i ∈ s, (X.profit i : ℝ) := by
  classical
  unfold Instance.value
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,Rat.cast_add,ih]

theorem shifts_bound
    (limits : ∀ i ∈ all, 0 ≤ release i ∧ deadline i ≤ X.capacity)
    (h : Marked X all start marks points) (hy : InWindows X release deadline s y)
    (hs : s ⊆ all) (j : ℕ) :
    assigned s (fun i => (X.profit i : ℝ)) marks j ≤
      4 * (X.value (shifts X release deadline all start marks j).tasks : ℝ) := by
  obtain ⟨u,hu,hw⟩ := exists_shift s start marks (fun i => (X.profit i : ℝ))
    (show 0 < 2^j by positivity)
  have he : (2:ℝ) * ((2^j : ℕ) : ℝ) = 2^(j+1) := by simp [pow_succ']
  simp only [he] at hw
  rw [← cast_profit] at hw
  exact hw.trans (by
    have hu' := List.mem_range.mpr (mem_range.mp hu)
    have hbest := X.le_best (List.mem_map.mpr
      ⟨u,hu',rfl⟩ : shifted X release deadline all start marks (2^j) u ∈
        (List.range (2*2^j)).map (shifted X release deadline all start marks (2^j)))
    have hh := (shift_comparison limits h hy hs (2^j) u).trans
      (mul_le_mul_of_nonneg_left hbest (by norm_num : (0:ℚ) ≤ 4))
    unfold shifts
    exact_mod_cast hh)

def byScales (n : ℕ) (X : Instance ι) (release deadline : ι → ℚ) (all : Finset ι)
    (start marks : ι → ℕ) :=
  X.best ((List.range n).map (shifts X release deadline all start marks))

theorem choices_valid (js : List ℕ)
    (limits : ∀ i ∈ all, 0 ≤ release i ∧ deadline i ≤ X.capacity)
    (h : Marked X all start marks points) :
    let a := X.best (js.map (shifts X release deadline all start marks))
    a.tasks ⊆ all ∧ InWindows X release deadline a.tasks (fun i => a.addr i) := by
  apply best_preserves (X := X) (js.map (shifts X release deadline all start marks)) (fun a => a.tasks ⊆ all ∧
    InWindows X release deadline a.tasks (fun i => a.addr i))
  · exact ⟨empty_subset _,X.skip_valid,by simp [Instance.skip]⟩
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact shifts_valid limits h j

theorem byScales_valid (n : ℕ)
    (limits : ∀ i ∈ all, 0 ≤ release i ∧ deadline i ≤ X.capacity)
    (h : Marked X all start marks points) :
    let a := byScales n X release deadline all start marks
    a.tasks ⊆ all ∧ InWindows X release deadline a.tasks (fun i => a.addr i) :=
  choices_valid (List.range n) limits h

theorem byScales_bound {n : ℕ} (hn : 7 ≤ n)
    (limits : ∀ i ∈ all, 0 ≤ release i ∧ deadline i ≤ X.capacity)
    (h : Marked X all start marks points) (hy : InWindows X release deadline s y)
    (hs : s ⊆ all) (touches : ι → ℕ)
    (hm : ∀ i ∈ s, 1 ≤ marks i ∧ marks i ≤ 2*touches i) :
    ((X.value s:ℝ) - 2*moment s (fun i => (X.profit i : ℝ)) touches/128)/28 ≤
      (X.value (byScales n X release deadline all start marks).tasks : ℝ) := by
  obtain ⟨j,hj,hj'⟩ := seven_scales s (fun i => (X.profit i:ℝ)) touches marks
    (fun i _ => Rat.cast_nonneg.mpr (X.profit_nonneg i)) hm
  have ht := hj'.trans (shifts_bound limits h hy hs j)
  have hb : (X.value (shifts X release deadline all start marks j).tasks : ℝ) ≤
      (X.value (byScales n X release deadline all start marks).tasks : ℝ) :=
    Rat.cast_le.mpr (X.le_best (List.mem_map.mpr ⟨j,List.mem_range.mpr ((mem_range.mp hj).trans_le hn),rfl⟩))
  rw [cast_profit X s]
  linarith only [ht,hb]

end SAP.Quantitative.Windows
