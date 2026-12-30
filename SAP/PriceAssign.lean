/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceLoad

@[expose] public section

/-! One choice per task gives a feasible fractional assignment. -/
namespace SAP.Quantitative.Price
open Finset Cells
open Tiny (mass mass_pos mass_le)
open Cutoff (e η n)
noncomputable section
variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {p : ℚ} {t : ℕ} {u : Place t} {s : Finset ι} {i j : ι}

variable {κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem assign (hp : 0 < p) (hy : X.Fits s y) (place : κ → Place t) (permit : ι → κ → Prop)
    (ho : ∀ i ∈ s, ∃ d, Little X y D a p i (place d) ∧ permit i d) :
    ∃ x, Fractional X (fun _ : κ => width t p) η x ∧
      fractionalValue X x = mass * X.value s ∧
      ∀ i d, 0 < x i d → i ∈ s ∧ Little X y D a p i (place d) ∧ permit i d := by
  let f (i : ι) := if h : i ∈ s then some (ho i h).choose else none
  have chose (i : ι) (hi : i ∈ s) (d : κ) (hd : f i = some d) :
      Little X y D a p i (place d) ∧ permit i d := by
    have he : (ho i hi).choose = d := by simpa [f,hi] using hd
    exact he ▸ (ho i hi).choose_spec
  have one (i) (hi : i ∈ s) (d : κ) :
      Tiny.fraction s f i d = if (ho i hi).choose = d then mass else 0 := by
    simp [Tiny.fraction,f,hi]
  have ok (i d) (h : 0 < Tiny.fraction s f i d) :
      i ∈ s ∧ Little X y D a p i (place d) ∧ permit i d := by
    unfold Tiny.fraction at h
    split at h
    next ha => exact ⟨ha.1,chose i ha.1 d ha.2⟩
    next => exact False.elim ((lt_irrefl _) h)
  refine ⟨Tiny.fraction s f,⟨fun _ => wd t hp,?_,?_,?_,?_⟩,?_,ok⟩
  · intro i d
    unfold Tiny.fraction
    split
    · exact mass_pos.le
    · exact le_rfl
  · intro i
    by_cases hi : i ∈ s
    · simpa [one i hi] using mass_le
    · simp [Tiny.fraction,hi]
  · intro i d hd
    exact (ok i d hd).2.1.small
  · intro d t
    let T := univ.filter (fun i => (i ∈ s ∧ f i = some d) ∧ X.Active i t)
    have ht (i) (hi : i ∈ T) := (mem_filter.mp hi).2
    have eq : (∑ i, Tiny.fraction s f i d * demand X t i) = mass*T.sum X.height := by
      unfold T
      rw [mul_sum,sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [Tiny.fraction,demand]
      split <;> split <;> simp_all
    rw [eq]
    exact load hy hp t (fun i hi => (ht i hi).1.1) (fun i hi => (ht i hi).2)
      (fun i hi => (chose i (ht i hi).1.1 d (ht i hi).1.2).1)
  · rw [fractionalValue,Instance.value,mul_sum,←sum_filter_of_ne (s := univ) (p := (· ∈ s))]
    · rw [show (univ.filter (· ∈ s)) = s by ext; simp]
      apply sum_congr rfl
      intro i hi
      simp [one i hi,mul_comm]
    · intro i _ h
      by_contra he
      simp [Tiny.fraction,he] at h

end
end SAP.Quantitative.Price
