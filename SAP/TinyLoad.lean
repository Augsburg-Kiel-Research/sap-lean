/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TinyScale
public import SAP.LowerGuards

@[expose] public section

/-! No splitting of a task across address bands is needed. A single
constant fraction in the chosen cell pays for the protrusion past the
source interval, the contraction and the extra cell of every band. -/
namespace SAP.Tiny
open Finset Cells Quantitative.Cutoff

variable {ι κ : Type} {X : Instance ι} {s : Finset ι} {y : ι → ℝ}
    {room : ι → ℚ}

abbrev Place := Bool × trial.Cell
noncomputable def inward (X : Instance ι) (y : ι → ℝ) (side : Bool) (i : ι) :=
  if side then (X.capacity:ℝ)-y i-X.height i else y i

theorem inward_fits (hy : X.Fits s y) (side : Bool) : X.Fits s (inward X y side) := by
  cases side
  · exact hy
  · exact Lower.reflect hy

def width (p : Place) := trial.width p.2.1
def mass : ℚ := 1-4*e
theorem mass_pos : 0 < mass := by norm_num [mass,e,n]
theorem mass_le : mass ≤ 1 := by norm_num [mass,e,n]

structure UsesAt (τ : ℚ) (X : Instance ι) (y : ι → ℝ) (room : ι → ℚ) (i : ι) (p : Place) : Prop where
  pos : 0 < room i
  tiny : X.height i ≤ τ*room i
  located : trial.Location (room i) (inward X y p.1 i) p.2

abbrev Uses := @UsesAt ι σ

variable {τ : ℚ} {i : ι} {p : Place}

theorem UsesAt.height (u : UsesAt τ X y room i p) (ht : τ ≤ 1/2^2000) :
    X.height i ≤ delta η * width p := small_at u.pos u.located u.tiny ht

theorem Uses.height (u : Uses X y room i p) : X.height i ≤ delta η * width p :=
  small u.pos u.located u.tiny

theorem UsesAt.slack (u : UsesAt τ X y room i p) (ht : τ ≤ 1/2^2000) :
    X.height i ≤ e^2 * trial.step p.2.1 := by
  have hw : width p ≤ trial.step p.2.1 :=
    mul_le_of_le_one_left (trial.step_pos _).le
      (trial.ratio_high.trans (by linarith [trial.pos]))
  have hd : delta η ≤ e^2 := (delta_le_cube _).trans (by norm_num [η,e,n])
  exact (u.height ht).trans (mul_le_mul hd hw (trial.width_pos _).le (sq_nonneg e))

theorem Uses.slack (u : Uses X y room i p) : X.height i ≤ e^2 * trial.step p.2.1 :=
  UsesAt.slack u sigma_bound

theorem load_at (hτ : τ ≤ 1/2^2000) (hy : X.Fits s y) (t : ℚ) {T : Finset ι} (hs : T ⊆ s)
    (ht : ∀ i ∈ T, X.Active i t) (hu : ∀ i ∈ T, UsesAt τ X y room i p) :
    mass*T.sum X.height ≤ width p := by
  have hw := trial.step_pos p.2.1
  have hb : T.sum X.height ≤ (1+e^2)*trial.step p.2.1 := by
    apply slot_volume (bottom := (trial.source p.2:ℝ)) (inward_fits hy p.1) hs ht
      (by positivity) (fun i hi => (hu i hi).located.lower)
    intro i hi
    have hh := Rat.cast_le (K := ℝ) |>.mpr ((hu i hi).slack hτ)
    push_cast at hh ⊢
    linarith only [hh,(hu i hi).located.upper]
  apply (mul_le_mul_of_nonneg_left hb mass_pos.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right trial.load_ratio hw.le

theorem load (hy : X.Fits s y) (t : ℚ) {T : Finset ι} (hs : T ⊆ s)
    (ht : ∀ i ∈ T, X.Active i t) (hu : ∀ i ∈ T, Uses X y room i p) :
    mass*T.sum X.height ≤ width p :=
  load_at sigma_bound hy t hs ht hu

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def fraction (s : Finset ι) (f : ι → Option κ) (i : ι) (c : κ) :=
  if i ∈ s ∧ f i = some c then mass else 0

theorem assign_at (hτ : τ ≤ 1/2^2000) (hy : X.Fits s y) (place : κ → Place) (permit : ι → κ → Prop)
    (ho : ∀ i ∈ s, ∃ d, UsesAt τ X y room i (place d) ∧ permit i d) :
    ∃ x, Fractional X (fun d => width (place d)) η x ∧
      fractionalValue X x = mass * X.value s ∧
      ∀ i d, 0 < x i d → i ∈ s ∧ UsesAt τ X y room i (place d) ∧ permit i d := by
  let f (i : ι) := if h : i ∈ s then some (ho i h).choose else none
  have chose (i : ι) (hi : i ∈ s) (d : κ) (hd : f i = some d) :
      UsesAt τ X y room i (place d) ∧ permit i d := by
    have he : (ho i hi).choose = d := by simpa [f,hi] using hd
    exact he ▸ (ho i hi).choose_spec
  have one (i) (hi : i ∈ s) (d : κ) :
      fraction s f i d = if (ho i hi).choose = d then mass else 0 := by
    simp [fraction,f,hi]
  have ok (i d) (h : 0 < fraction s f i d) :
      i ∈ s ∧ UsesAt τ X y room i (place d) ∧ permit i d := by
    unfold fraction at h
    split at h
    next ha => exact ⟨ha.1,chose i ha.1 d ha.2⟩
    next => exact False.elim ((lt_irrefl _) h)
  refine ⟨fraction s f,⟨fun _ => trial.width_pos _,?_,?_,?_,?_⟩,?_,ok⟩
  · intro i d
    unfold fraction
    split
    · exact mass_pos.le
    · exact le_rfl
  · intro i
    by_cases hi : i ∈ s
    · simpa [one i hi] using mass_le
    · simp [fraction,hi]
  · intro i d hd
    exact (ok i d hd).2.1.height hτ
  · intro d t
    let T := univ.filter (fun i => (i ∈ s ∧ f i = some d) ∧ X.Active i t)
    have ht (i) (hi : i ∈ T) := (mem_filter.mp hi).2
    have eq : (∑ i, fraction s f i d * demand X t i) = mass*T.sum X.height := by
      unfold T
      rw [mul_sum,sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [fraction,demand]
      split <;> split <;> simp_all
    rw [eq]
    exact load_at hτ hy t (fun i hi => (ht i hi).1.1) (fun i hi => (ht i hi).2)
      (fun i hi => (chose i (ht i hi).1.1 d (ht i hi).1.2).1)
  · rw [fractionalValue,Instance.value,mul_sum,←sum_filter_of_ne (s := univ) (p := (· ∈ s))]
    · rw [show (univ.filter (· ∈ s)) = s by ext; simp]
      apply sum_congr rfl
      intro i hi
      simp [one i hi,mul_comm]
    · intro i _ h
      by_contra he
      simp [fraction,he] at h

theorem assign (hy : X.Fits s y) (place : κ → Place) (permit : ι → κ → Prop)
    (ho : ∀ i ∈ s, ∃ d, Uses X y room i (place d) ∧ permit i d) :
    ∃ x, Fractional X (fun d => width (place d)) η x ∧
      fractionalValue X x = mass * X.value s ∧
      ∀ i d, 0 < x i d → i ∈ s ∧ Uses X y room i (place d) ∧ permit i d :=
  assign_at sigma_bound hy place permit ho

end SAP.Tiny
