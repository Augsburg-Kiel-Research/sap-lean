/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionPalette

@[expose] public section

/-! A single fractional cell per kept tiny label is sufficient, including
the labels transferred to the opposite edge. -/
namespace SAP.Position
open Finset Cells
open Quantitative.Cutoff (e η n σ)
open Tiny (group omitted)

variable {ι κ : Type} {X : Instance ι} {s : Finset ι} {y : ι → ℝ}
    {room : ι → ℚ} {side : ι → Bool} (A : Plan)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def fraction (s : Finset ι) (f : ι → Option κ) (i : ι) (c : κ) :=
  if i ∈ s ∧ f i = some c then mass else 0

theorem assign (hy : X.Fits s y) (place : κ → Place) (permit : ι → κ → Prop)
    (ho : ∀ i ∈ s, ∃ d, Uses A X y room side i (place d) ∧ permit i d) :
    ∃ x, Fractional X (fun d => A.width (place d)) η x ∧
      fractionalValue X x = mass * X.value s ∧
      ∀ i d, 0 < x i d → i ∈ s ∧ Uses A X y room side i (place d) ∧ permit i d := by
  let f (i : ι) := if h : i ∈ s then some (ho i h).choose else none
  have chose (i : ι) (hi : i ∈ s) (d : κ) (hd : f i = some d) :
      Uses A X y room side i (place d) ∧ permit i d := by
    have he : (ho i hi).choose = d := by simpa [f,hi] using hd
    exact he ▸ (ho i hi).choose_spec
  have one (i) (hi : i ∈ s) (d : κ) :
      fraction s f i d = if (ho i hi).choose = d then mass else 0 := by
    simp [fraction,f,hi]
  have ok (i d) (h : 0 < fraction s f i d) :
      i ∈ s ∧ Uses A X y room side i (place d) ∧ permit i d := by
    unfold fraction at h
    split at h
    next ha => exact ⟨ha.1,chose i ha.1 d ha.2⟩
    next => exact False.elim ((lt_irrefl _) h)
  refine ⟨fraction s f,⟨fun _ => A.width_pos _,?_,?_,?_,?_⟩,?_,ok⟩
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
    exact (ok i d hd).2.1.height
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
    exact load (P := A) (side := side) (room := room) (p := place d) hy t (fun i hi => (ht i hi).1.1) (fun i hi => (ht i hi).2)
      (fun i hi => (chose i (ht i hi).1.1 d (ht i hi).1.2).1)
  · rw [fractionalValue,Instance.value,mul_sum,←sum_filter_of_ne (s := univ) (p := (· ∈ s))]
    · rw [show (univ.filter (· ∈ s)) = s by ext; simp]
      apply sum_congr rfl
      intro i hi
      simp [one i hi,mul_comm]
    · intro i _ h
      by_contra he
      simp [fraction,he] at h

variable {P : Classes ι} {a : ℕ} {g : ℤ} {z : ι → Choice}

omit [Fintype κ] [DecidableEq κ] in
theorem one_group (hy : P.X.Fits P.s y) (ht : P.τ = σ)
    (hz : Divided P z y) (hs : Sides P y side)
    (ha : a ∈ range n) (t : Finset ι) (h : t ⊆ tasks P P.S a g) :
    ∃ x : ι → palette P.r a g → ℚ,
      Fractional P.X (fun d : palette P.r a g => A.width d) η x ∧
      fractionalValue P.X x = mass * P.X.value t ∧
      ∀ i d, 0 < x i d → i ∈ t ∧ Uses A P.X y P.room side i d ∧ FitsPath P z i d := by
  have sub (i) (hi : i ∈ t) : i ∈ P.S :=
    (mem_filter.mp (mem_filter.mp (h hi)).1).1
  have st : t ⊆ P.s := fun _ hi => sub_near P (mem_filter.mp (sub _ hi)).1
  apply assign A (hy.restrict st) (fun d : palette P.r a g => d.val)
    (fun i d => FitsPath P z i d.val)
  intro i hi
  obtain ⟨p,hp,hf⟩ := place A hy ht hz hs (sub i hi)
  obtain ⟨hk,he⟩ := mem_filter.mp (h hi)
  have hl := listed ha (mem_filter.mp hk).2 hf
  rw [he] at hl
  exact ⟨⟨p,hl⟩,hp,hf⟩

end SAP.Position
