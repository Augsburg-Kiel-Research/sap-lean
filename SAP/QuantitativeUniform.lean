/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeLowReduction

@[expose] public section

/-!
# A uniform address interval with a prescribed set of eligible labels

Combine the exact large-task sweep with a single cell for smaller
tasks. A third of the comparison profit suffices in constant-pair
runs. The interval is translated back to its physical address.
-/
namespace SAP.Quantitative.Uniform
open Finset Cells Cells.Fixed

structure Slot (C : ℚ) where
  lo : ℚ
  w : ℚ
  positive : 0 < w
  bottom : 0 ≤ lo
  top : lo + w ≤ C

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    {X : Instance ι} {m : ℕ} (T : Schedule X m) (p : Slot X.capacity) (all : Finset ι)

def legal (p : Slot X.capacity) (all : Finset ι) (a : Answer ι) :=
  X.Valid a ∧ a.tasks ⊆ all ∧
  ∀ i ∈ a.tasks, p.lo ≤ a.addr i ∧ a.addr i + X.height i ≤ p.lo + p.w

def Compare (X : Instance ι) (p : Slot X.capacity) (all s : Finset ι) (y : ι → ℝ) :=
  X.Fits s y ∧ s ⊆ all ∧
  ∀ i ∈ s, p.lo ≤ y i ∧ y i + X.height i ≤ ((p.lo+p.w:ℚ):ℝ)

def ε : ℚ := 1/4

def config := setup T (fun _ : Fin 1 => p.w) (fun i _ => decide (i ∈ all))
  (fun _ => p.positive) ε (by norm_num [ε]) (by norm_num [ε])

def tiny : Answer ι :=
  ⟨(config T p all).best.answer,(config T p all).best.positions (fun _ => p.lo)⟩

theorem tiny_legal : legal (X := X) p all (tiny T p all) := by
  let C := (config T p all).best
  have hw : C.width = fun _ => p.w := (config T p all).best_parameters.1
  have hp : C.permit = fun i _ => decide (i ∈ all) := (config T p all).best_parameters.2.1
  have hr := C.ready (fun _ => p.lo) (fun _ => p.bottom)
    (by rw [hw]; exact fun _ => p.top)
    (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))
  refine ⟨hr.fits C.accuracy C.upper (fun i hi => (assigned_iff _ _).mp hi),?_,?_⟩
  · intro i hi
    obtain ⟨c,hc⟩ := (assigned_iff _ _).mp hi
    have hh := (C.allowed_pair hc).1
    rw [hp] at hh
    exact of_decide_eq_true hh
  · intro i hi
    obtain ⟨c,hc⟩ := (assigned_iff _ _).mp hi
    have hh := hr.in_cell C.accuracy C.upper (C.mem_group.mpr hc)
    change p.lo ≤ (tiny T p all).addr i ∧
      (tiny T p all).addr i + X.height i ≤ p.lo + C.width c at hh
    rw [hw] at hh
    exact hh

def sub (X : Instance ι) (p : Slot X.capacity) : Instance ι :=
  {X with capacity := p.w,cap_pos := p.positive}

variable {p all} {s : Finset ι} {y : ι → ℝ}

omit [Fintype ι] [LinearOrder ι] in
theorem Compare.fit (h : Compare X p all s y) :
    (sub X p).Fits s (fun i => y i - p.lo) := by
  constructor
  · exact fun i hi => sub_nonneg.mpr (h.2.2 i hi).1
  · intro i hi
    have hu := (h.2.2 i hi).2
    rw [Rat.cast_add] at hu
    change y i - p.lo + X.height i ≤ p.w
    linarith
  · intro i hi j hj ne hm
    rcases h.1.sep i hi j hj ne hm with hl | hl
    · left; simp only [sub]; linarith
    · right; simp only [sub]; linarith

omit [Fintype ι] [LinearOrder ι] in
theorem Compare.restrict (h : Compare X p all s y) {u : Finset ι} (hu : u ⊆ s) :
    Compare X p all u y := ⟨h.1.restrict hu,hu.trans h.2.1,fun i hi => h.2.2 i (hu hi)⟩

def unit (s : Finset ι) (i : ι) (_ : Fin 1) : ℚ := if i ∈ s then 1 else 0

theorem tiny_bound (h : Compare X p all s y)
    (hs : ∀ i ∈ s, X.height i ≤ Cells.delta (ε/32)*p.w) :
    X.value s ≤ 2*X.value (tiny T p all).tasks := by
  let C := config T p all
  have hx : Fractional X C.width C.η (unit s) := by
    refine ⟨C.positive,?_,?_,?_,?_⟩
    · intro i _
      unfold unit; split <;> norm_num
    · intro i
      simp only [Fin.sum_univ_one,unit]
      split <;> norm_num
    · intro i c hi
      exact hs i (by by_contra hn; simp [unit,hn] at hi)
    · intro c t
      let a : Answer ι := ⟨s,fun _ => 0⟩
      have hl := (((sub X p).selected a.tasks).load_le_peak t).trans h.fit.peak
      rw [Rows.selected_load,Rows.live,sum_filter] at hl
      calc
        _ = ∑ i ∈ s, unit s i c * demand X t i := by
          symm
          exact sum_subset (subset_univ _) (fun i _ hi => by simp [unit,hi])
        _ = ∑ i ∈ s, (if X.Active i t then X.height i else 0) :=
          sum_congr rfl fun i hi => by simp [unit,hi,demand]
        _ ≤ _ := hl
  have allow : ∀ i c, 0 < unit s i c → C.permit i c = true :=
    fun i _ hi => decide_eq_true (h.2.1 (by by_contra hn; simp [unit,hn] at hi))
  have he := C.best_approx hx allow
    (by simp only [C,config,setup]; omega) (by simp only [C,config,setup]; omega)
  have hv : fractionalValue X (unit s) = X.value s := by
    simp only [fractionalValue,Fin.sum_univ_one]
    simp only [unit,mul_ite,mul_one,mul_zero,← sum_filter]
    simp [Instance.value]
  rw [hv] at he
  change (1-11*(ε/32))*X.value s ≤ X.value (tiny T p all).tasks at he
  unfold ε at he
  linarith only [he,X.value_nonneg s]

def bound : ℕ := 2^200

theorem sufficient : 1 ≤ (bound:ℚ)*Cells.delta (ε/32) := by
  rw [delta_eq]
  norm_num [bound,ε]

def large (p : Slot X.capacity) (all : Finset ι) : Answer ι :=
  let a := Explicit.large (sub X p) bound (T.ids.filter fun i => decide (i ∈ all))
  ⟨a.tasks,fun i => p.lo+a.addr i⟩

omit [Fintype ι] in
theorem large_legal (p : Slot X.capacity) (all : Finset ι) :
    legal (X := X) p all (large T p all) := by
  let ids := T.ids.filter fun i => decide (i ∈ all)
  let a := Explicit.large (sub X p) bound ids
  have ha : (sub X p).Valid a := Explicit.large_valid _ _ _
  have hb (i : ι) (hi : i ∈ a.tasks) :
      p.lo ≤ p.lo + a.addr i ∧ p.lo + a.addr i + X.height i ≤ p.lo + p.w := by
    have hu : (a.addr i:ℝ) + X.height i ≤ p.w := ha.top i hi
    have hu' : a.addr i + X.height i ≤ p.w := by exact_mod_cast hu
    exact ⟨le_add_of_nonneg_right (Rat.cast_nonneg.mp (ha.bottom i hi)),
      by rw [add_assoc]; exact add_le_add_right hu' _⟩
  refine ⟨?_,?_,hb⟩
  · constructor
    · intro i hi
      exact Rat.cast_nonneg.mpr (p.bottom.trans (hb i hi).1)
    · intro i hi
      rw [← Rat.cast_add,Rat.cast_le]
      exact (hb i hi).2.trans p.top
    · intro i hi j hj ne hm
      change ((p.lo+a.addr i:ℚ):ℝ) + X.height i ≤ ((p.lo+a.addr j:ℚ):ℝ) ∨
        ((p.lo+a.addr j:ℚ):ℝ) + X.height j ≤ ((p.lo+a.addr i:ℚ):ℝ)
      have hs := ha.sep i hi j hj ne hm
      simp only [Rat.cast_add,add_assoc,add_le_add_iff_left]
      exact hs
  · intro i hi
    have hm := (Explicit.large_only (sub X p) bound (ids := ids) hi).1
    exact of_decide_eq_true (List.mem_filter.mp hm).2

omit [Fintype ι] in
theorem large_bound (h : Compare X p all s y)
    (hs : ∀ i ∈ s, ¬ X.height i ≤ Cells.delta (ε/32)*p.w) :
    X.value s ≤ X.value (large T p all).tasks := by
  let ids := T.ids.filter fun i => decide (i ∈ all)
  apply Explicit.large_max (sub X p) bound (ids := ids) (T.nodup.filter _) ⟨_,h.fit⟩
  intro i hi
  refine ⟨List.mem_filter.mpr ⟨T.all i,decide_eq_true (h.2.1 hi)⟩,?_⟩
  change p.w ≤ (bound:ℚ)*X.height i
  have he := mul_le_mul_of_nonneg_right sufficient p.positive.le
  rw [one_mul,mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left (le_of_not_ge (hs i hi)) (Nat.cast_nonneg _))

def solve (p : Slot X.capacity) (all : Finset ι) :=
  X.better (large T p all) (tiny T p all)

theorem solve_legal (p : Slot X.capacity) (all : Finset ι) : legal (X := X) p all (solve T p all) := by
  rw [solve,Instance.better]
  split
  · exact tiny_legal _ _ _
  · exact large_legal _ _ _

theorem solve_bound (h : Compare X p all s y) :
    X.value s ≤ 3*X.value (solve T p all).tasks := by
  let f (i : ι) := X.height i ≤ Cells.delta (ε/32)*p.w
  have ht := tiny_bound T (h.restrict (filter_subset f s)) (fun _ hi => (mem_filter.mp hi).2)
  have hl := large_bound T (h.restrict (filter_subset (fun i => ¬ f i) s))
    (fun _ hi => (mem_filter.mp hi).2)
  have he : X.value (s.filter f) + X.value (s.filter fun i => ¬ f i) = X.value s :=
    sum_filter_add_sum_filter_not _ _ _
  rw [solve,Instance.better]
  split <;> linarith

end SAP.Quantitative.Uniform
