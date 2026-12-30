/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeWindows
public import SAP.QuantitativeLocalRatio

@[expose] public section

/-!
# A deterministic quarter guarantee at a common cut

All candidates are generated from rational input data. The approximation
compares with any subfamily with a common slot and any feasible real
addresses in the prescribed windows. The bound on the candidate count
is independent of the magnitudes of heights and window endpoints.
-/
namespace SAP.Quantitative.Windows

open Finset LocalRatio

variable {ι : Type} [LinearOrder ι] (X : Instance ι) (release deadline : ι → ℚ) (all : Finset ι)

def task (z : ι ×ₗ ℚ) := (ofLex z).1

def bottom (z : ι ×ₗ ℚ) := (ofLex z).2 - X.height (task z)

def allowed (z : ι ×ₗ ℚ) :=
  release (task z) ≤ bottom X z ∧ bottom X z + X.height (task z) ≤ deadline (task z)

instance (z : ι ×ₗ ℚ) : Decidable (allowed X release deadline z) := by
  unfold allowed
  infer_instance

def candidates :=
  (((all ×ˢ ends X release all).image toLex).filter (allowed X release deadline))

def solve := LocalRatio.solve X task (bottom X) (candidates X release deadline all)

theorem candidate_count :
    (candidates X release deadline all).card ≤
      all.card * (all.card * ((all.card+1)^3 *
        ((all.card+1) * (6*all.card*all.card+all.card+1)))) := by
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul_left _ (ends_card X release all)

variable {X release deadline all} {s : Finset ι} {y : ι → ℝ} {time : ℚ}

theorem mem_candidates {z : ι ×ₗ ℚ} (hz : z ∈ candidates X release deadline all) :
    task z ∈ all ∧ allowed X release deadline z := by
  obtain ⟨hm,ha⟩ := mem_filter.mp hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  exact ⟨(mem_product.mp hp).1,ha⟩

theorem solve_valid (hwin : ∀ i ∈ all, 0 ≤ release i ∧ deadline i ≤ X.capacity) :
    let a := solve X release deadline all
    a.tasks ⊆ all ∧ InWindows X release deadline a.tasks (fun i => (a.addr i:ℝ)) := by
  let c := candidates X release deadline all
  let t := selected X task (bottom X) c
  have limits (z : ι ×ₗ ℚ) (hz : z ∈ c) :
      0 ≤ bottom X z ∧ bottom X z + X.height (task z) ≤ X.capacity := by
    obtain ⟨hi,h⟩ := mem_candidates hz
    exact ⟨(hwin _ hi).1.trans h.1,h.2.trans (hwin _ hi).2⟩
  have hv := (solve_spec limits).1
  obtain ⟨ht,hf,_⟩ := (lists X task (bottom X)).run_spec (s := c) le_rfl
    (fun z _ => X.profit_nonneg (task z))
  change t.image task ⊆ all ∧ InWindows X release deadline (t.image task)
    (fun i => (address task (bottom X) t i : ℝ))
  refine ⟨?_,hv,?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (mem_candidates (ht hz)).1
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have ha := (mem_candidates (ht hz)).2
    rw [address_eq (t := t) hf hz,← Rat.cast_add]
    exact ⟨Rat.cast_le.mpr ha.1,Rat.cast_le.mpr ha.2⟩

theorem Listed.comparison {e : ι → ℚ} (h : Listed X release deadline all s e)
    (hs : s ⊆ all) :
    ∃ t ⊆ candidates X release deadline all,
      (lists X task (bottom X)).Independent t ∧ t.image task = s := by
  let name (i : ι) := toLex (i,e i)
  refine ⟨s.image name,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨he,hlo,hhi⟩ := h.1 i hi
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(i,e i),mem_product.mpr ⟨hs hi,he⟩,rfl⟩,?_⟩
    change release i ≤ e i - X.height i ∧ e i - X.height i + X.height i ≤ deadline i
    exact ⟨le_sub_iff_add_le.mpr hlo,by rwa [sub_add_cancel]⟩
  · intro a ha b hb ne hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have hij : i ≠ j := fun he => ne (congrArg name he)
    have hcross := hc.resolve_left hij
    change e i - X.height i < e j - X.height j + X.height j ∧
      e j - X.height j < e i - X.height i + X.height i at hcross
    rcases h.2 i hi j hj hij with h₁ | h₂ <;> linarith
  · rw [image_image]
    exact image_id

/-- This covers empty inputs and window lists that contain infeasible
individual tasks. A comparison is allowed to omit any task. -/
theorem quarter (hwin : ∀ i ∈ all, 0 ≤ release i ∧ deadline i ≤ X.capacity)
    (hy : InWindows X release deadline s y)
    (live : ∀ i ∈ s, X.Active i time) (h : s ⊆ all) :
    X.value s ≤ 4 * X.value (solve X release deadline all).tasks := by
  obtain ⟨t,ht,hp,e,he⟩ := list_half hy live h
  obtain ⟨u,hu,hf,himage⟩ := he.comparison (ht.trans h)
  have limits (z : ι ×ₗ ℚ) (hz : z ∈ candidates X release deadline all) :
      0 ≤ bottom X z ∧ bottom X z + X.height (task z) ≤ X.capacity := by
    obtain ⟨hi,h'⟩ := mem_candidates hz
    exact ⟨(hwin _ hi).1.trans h'.1,h'.2.trans (hwin _ hi).2⟩
  have hq := (solve_spec limits).2 u hu hf
  rw [himage] at hq
  unfold solve
  linarith only [hp,hq]

theorem common_slot [Fintype ι] (h : ∀ i, X.Active i time) :
    let a := solve X (fun _ => 0) (fun _ => X.capacity) univ
    X.Approx 4 a.tasks a.addr := by
  have limits : ∀ _i ∈ (univ : Finset ι), (0:ℚ) ≤ 0 ∧ X.capacity ≤ X.capacity :=
    fun _ _ => ⟨le_rfl,le_rfl⟩
  refine ⟨(solve_valid (X := X) (release := fun _ => 0)
    (deadline := fun _ => X.capacity) limits).2.fits,?_⟩
  rintro s ⟨y,hy⟩
  apply quarter (X := X) (release := fun _ => 0)
    (deadline := fun _ => X.capacity) (time := time) (y := y) limits _ (fun i _ => h i)
    (subset_univ _)
  exact ⟨hy,fun i hi => ⟨by simpa using hy.bottom i hi,hy.top i hi⟩⟩

end SAP.Quantitative.Windows
