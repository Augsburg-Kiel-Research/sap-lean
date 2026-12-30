/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.GridSweep

@[expose] public section

/-! Address discretization without a bound on the denominators. Round each
address down to the largest grid point below it. The crucial property
is closure under adding a selected height when the top fits in the strip. -/
namespace SAP.Explicit
variable {ι : Type}

/-- Starting boundaries and sums of at most q allowed heights. -/
def grid (B H : List ℚ) : ℕ → List ℚ
  | 0 => B
  | q+1 => (grid B H q).flatMap (fun x => x :: H.map (x + ·))

theorem grid_length (B H : List ℚ) (q : ℕ) :
    (grid B H q).length = B.length * (H.length+1)^q := by
  induction q with
  | zero => simp [grid]
  | succ q ih =>
    simp only [grid,List.length_flatMap,List.length_cons,List.length_map,
      List.map_const', List.sum_replicate_nat, ih, Nat.pow_succ,mul_assoc]

variable {B H : List ℚ} {q : ℕ} {a z u : ℚ}

theorem mem_step :
    z ∈ grid B H (q+1) ↔ z ∈ grid B H q ∨ ∃ b ∈ grid B H q, ∃ h ∈ H, b+h = z := by
  simp [grid,List.mem_flatMap,and_or_left,exists_or]

theorem mem_base (hz : z ∈ B) (H : List ℚ) (q : ℕ) : z ∈ grid B H q := by
  induction q with
  | zero => exact hz
  | succ q ih => exact mem_step.mpr (Or.inl ih)

theorem grid_nonneg (hb : ∀ b ∈ B, 0 ≤ b) (ha : 0 < a) (hh : ∀ h ∈ H, a ≤ h)
    (hz : z ∈ grid B H q) : 0 ≤ z := by
  induction q generalizing z with
  | zero => exact hb _ hz
  | succ q ih =>
    rcases mem_step.mp hz with he | ⟨b,hb',h,hh',rfl⟩
    · exact ih he
    · exact add_nonneg (ih hb') (ha.le.trans (hh _ hh'))

theorem shorter (hb : ∀ b ∈ B, 0 ≤ b) (_ha : 0 < a) (hh : ∀ h ∈ H, a ≤ h)
    (hz : z ∈ grid B H (q+1)) (hsmall : z < (q+1:ℕ)*a) : z ∈ grid B H q := by
  induction q generalizing z with
  | zero =>
    rcases mem_step.mp hz with he | ⟨b,hb',h,hh',rfl⟩
    · exact he
    · norm_num at hsmall
      linarith [hb b hb',hh h hh']
  | succ q ih =>
    rcases mem_step.mp hz with he | ⟨b,hb',h,hh',rfl⟩
    · exact he
    · refine mem_step.mpr (Or.inr ⟨b,ih hb' ?_,h,hh',rfl⟩)
      push_cast at hsmall ⊢
      linarith [hh h hh']

theorem add_mem (hb : ∀ b ∈ B, 0 ≤ b) (ha : 0 < a) (hh : ∀ h ∈ H, a ≤ h)
    (hz : z ∈ grid B H q) (hu : u ∈ H) (htop : z+u ≤ q*a) :
    z+u ∈ grid B H q := by
  have hs : z < q*a := by linarith [hh _ hu]
  cases q with
  | zero =>
    norm_num at hs
    exact (hs.not_ge (grid_nonneg hb ha hh hz)).elim
  | succ q =>
    exact mem_step.mpr (Or.inr ⟨z,shorter hb ha hh hz hs,u,hu,rfl⟩)

open Finset
theorem down (G : List ℚ) (h0 : 0 ∈ G) (y : ι → ℝ) :
    ∃ x : ι → ℚ, ∀ i, 0 ≤ y i → x i ∈ G ∧ (x i : ℝ) ≤ y i ∧
      ∀ b ∈ G, (b : ℝ) ≤ y i → b ≤ x i := by
  classical
  have ex (i : ι) : ∃ v : ℚ, 0 ≤ y i → v ∈ G ∧ (v : ℝ) ≤ y i ∧
      ∀ b ∈ G, (b : ℝ) ≤ y i → b ≤ v := by
    by_cases hi : 0 ≤ y i
    · let F := G.toFinset.filter (fun b : ℚ => (b : ℝ) ≤ y i)
      have hn : F.Nonempty := ⟨0,mem_filter.mpr ⟨List.mem_toFinset.mpr h0,by simpa⟩⟩
      obtain ⟨hm,hle⟩ := mem_filter.mp (max'_mem F hn)
      exact ⟨_,fun _ => ⟨List.mem_toFinset.mp hm,hle,fun b hb hy =>
        le_max' F b (mem_filter.mpr ⟨List.mem_toFinset.mpr hb,hy⟩)⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  exact Classical.skolem.mp ex

/-- Rounding preserves the direction of every contact and every boundary below
a task. A boundary above the old top stays above the new top. -/
theorem compress {X : Instance ι} {s : Finset ι} {y : ι → ℝ} (hy : X.Fits s y)
    (h0 : 0 ∈ B) (hb : ∀ b ∈ B, 0 ≤ b) (ha : 0 < a) (hh : ∀ h ∈ H, a ≤ h)
    (hc : X.capacity ≤ q*a) (hs : ∀ i ∈ s, X.height i ∈ H) :
    ∃ x : ι → ℚ, X.Fits s (fun i => (x i : ℝ)) ∧
      (∀ i ∈ s, x i ∈ grid B H q ∧ (x i : ℝ) ≤ y i ∧
        ∀ b ∈ B, (b : ℝ) ≤ y i → b ≤ x i) ∧
      (∀ i ∈ s, ∀ j ∈ s, y i + X.height i ≤ y j → x i + X.height i ≤ x j) := by
  obtain ⟨x,hx⟩ := down _ (mem_base h0 H q) y
  have h (i : ι) (hi : i ∈ s) := hx i (hy.bottom i hi)
  have ht (i : ι) (hi : i ∈ s) : (x i : ℝ) + X.height i ≤ X.capacity :=
    (add_le_add_left (h i hi).2.1 _).trans (hy.top i hi)
  have step (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hij : y i + X.height i ≤ y j) :
      x i + X.height i ≤ x j := by
    have hi' : x i + X.height i ≤ X.capacity := by exact_mod_cast ht i hi
    apply (h j hj).2.2 _ (add_mem hb ha hh (h i hi).1 (hs i hi) (hi'.trans hc))
    rw [Rat.cast_add]
    exact (add_le_add_left (h i hi).2.1 _).trans hij
  refine ⟨x, ⟨fun i hi => Rat.cast_nonneg.mpr (grid_nonneg hb ha hh (h i hi).1),ht,?_⟩,
    fun i hi => ⟨(h i hi).1,(h i hi).2.1,fun b h' => (h i hi).2.2 b (mem_base h' H q)⟩,step⟩
  intro i hi j hj ne hm
  rcases hy.sep i hi j hj ne hm with he | he
  · left; exact_mod_cast step i hi j hj he
  · right; exact_mod_cast step j hj i hi he

end SAP.Explicit
