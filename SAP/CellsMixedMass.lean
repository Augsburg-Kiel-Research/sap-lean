/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedAccess

@[expose] public section

/-!
# Fractional load at a mixed palette

Ordinary cells use one source edge. A reserve cell may collect from
both original edges, but each source starts below half a mesh step.
We charge the possible protrusion on each edge separately.
-/
namespace SAP.Mixed
open Finset Cells
open Quantitative.Cutoff (e η n)
open Tiny (Place trial width inward inward_fits)
open Position (mass mass_pos mass_le)

structure Use {ι : Type} (X : Instance ι) (y : ι → ℝ) (z : ι → ℚ) (D : ι → Bool)
    (i : ι) (p : Place) : Prop where
  source : Tiny.UsesAt (1/2^2000) X y z i (D i,p.2)
  regular : p.2.2.val ≠ trial.n → D i = p.1
  reserve : p.2.2.val = trial.n → 2*inward X y (D i) i ≤ trial.step p.2.1

theorem mass_width (p : Place) : mass*((1+2*e^2)*trial.step p.2.1) ≤ width p := by
  have hh : mass*(1+2*e^2) ≤ (1-4*trial.γ)*(1+trial.γ^2) := by
    norm_num [mass,e,n,trial]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh.trans trial.load_ratio) (trial.step_pos _).le

variable {ι κ : Type} {X : Instance ι} {y : ι → ℝ} {D : ι → Bool} {z : ι → ℚ}
    {s : Finset ι} {p : Place}

theorem load (hy : X.Fits s y) (t : ℚ) {U : Finset ι} (hs : U ⊆ s)
    (ht : ∀ i ∈ U, X.Active i t) (hu : ∀ i ∈ U, Use X y z D i p) :
    mass*U.sum X.height ≤ width p := by
  by_cases h : p.2.2.val = trial.n
  · have half (a : Bool) (V : Finset ι) (hv : V ⊆ U) (ha : ∀ i ∈ V, D i = a) :
        V.sum X.height ≤ (1/2+e^2)*trial.step p.2.1 := by
      have h' := inward_fits hy a
      have hw := trial.step_pos p.2.1
      apply slot_volume (bottom := 0) h' (hv.trans hs) (fun _ hi => ht _ (hv hi))
        (by positivity) (fun _ hi => h'.bottom _ (hs (hv hi)))
      intro i hi
      have hh := Rat.cast_le (K := ℝ) |>.mpr ((hu i (hv hi)).source.slack le_rfl)
      have hb := (hu i (hv hi)).reserve h
      rw [ha i hi] at hb
      change (X.height i:ℝ) ≤ ((e^2*trial.step p.2.1:ℚ):ℝ) at hh
      push_cast at hh ⊢
      linarith only [hb,hh]
    have h₀ := half true (U.filter fun i => D i = true) (filter_subset _ _)
      (fun _ hi => (mem_filter.mp hi).2)
    have h₁ := half false (U.filter fun i => ¬D i = true) (filter_subset _ _)
      (fun _ hi => Bool.eq_false_iff.mpr (mem_filter.mp hi).2)
    apply le_trans _ (mass_width p)
    apply mul_le_mul_of_nonneg_left _ mass_pos.le
    rw [← sum_filter_add_sum_filter_not U (fun i => D i = true)]
    linarith only [h₀,h₁]
  · have hh (i : ι) (hi : i ∈ U) : Tiny.UsesAt (1/2^2000) X y z i p := by
      have hp := (hu i hi).source
      rw [(hu i hi).regular h] at hp
      exact hp
    have hm : mass ≤ Tiny.mass := by norm_num [mass,Tiny.mass,e,n]
    exact (mul_le_mul_of_nonneg_right hm (sum_nonneg fun i _ => (X.pos i).le)).trans
      (Tiny.load_at le_rfl hy t hs ht hh)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def part (s : Finset ι) (f : ι → Option κ) (i : ι) (c : κ) :=
  if i ∈ s ∧ f i = some c then mass else 0

theorem assign (hy : X.Fits s y) (place : κ → Place) (permit : ι → κ → Prop)
    (ho : ∀ i ∈ s, ∃ d, Use X y z D i (place d) ∧ permit i d) :
    ∃ x, Fractional X (fun d => width (place d)) η x ∧
      (∀ i, (if i ∈ s then mass*X.profit i else 0) = ∑ c, X.profit i*x i c) ∧
      ∀ i d, 0 < x i d → permit i d := by
  let f (i : ι) := if h : i ∈ s then some (ho i h).choose else none
  have chose (i : ι) (hi : i ∈ s) (d : κ) (hd : f i = some d) :
      Use X y z D i (place d) ∧ permit i d := by
    have he : (ho i hi).choose = d := by simpa [f,hi] using hd
    exact he ▸ (ho i hi).choose_spec
  have one (i) (hi : i ∈ s) (d : κ) :
      part s f i d = if (ho i hi).choose = d then mass else 0 := by
    simp [part,f,hi]
  have ok (i d) (h : 0 < part s f i d) : Use X y z D i (place d) ∧ permit i d := by
    unfold part at h
    split at h
    next ha => exact chose i ha.1 d ha.2
    next => contradiction
  refine ⟨part s f,⟨fun _ => trial.width_pos _,?_,?_,?_,?_⟩,?_,fun i d h => (ok i d h).2⟩
  · exact fun _ _ => ite_nonneg mass_pos.le le_rfl
  · intro i
    by_cases hi : i ∈ s
    · simpa [one i hi] using mass_le
    · simp [part,hi]
  · intro i d hd
    exact (ok i d hd).1.source.height le_rfl
  · intro d t
    let U := univ.filter (fun i => (i ∈ s ∧ f i = some d) ∧ X.Active i t)
    have ht (i) (hi : i ∈ U) := (mem_filter.mp hi).2
    have he : (∑ i, part s f i d * demand X t i) = mass*U.sum X.height := by
      unfold U
      rw [mul_sum,sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [part,demand]
      split <;> split <;> simp_all
    rw [he]
    exact load hy t (fun i hi => (ht i hi).1.1) (fun i hi => (ht i hi).2)
      (fun i hi => (chose i (ht i hi).1.1 d (ht i hi).1.2).1)
  · intro i
    by_cases hi : i ∈ s
    · simp [one i hi,hi,mul_comm]
    · simp [part,hi]

end SAP.Mixed
