/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsProduct
public import SAP.Boxing

@[expose] public section

/-!
# An integral comparison with spare capacity

The cell permissions may incorporate the entire chosen path. Every
surviving pair has strictly positive fractional weight, hence all
permissions are preserved. No assumption on simultaneous starts is
needed. The assignment from the existence theorem is used in the
analysis of the game.
-/

namespace SAP.Cells
open Finset Choices

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (I : Instance ι) (w : κ → ℚ) (η : ℚ) (x : ι → κ → ℚ)

def demand (t : ℚ) (i : ι) : ℚ := if I.Active i t then I.height i else 0

def fractionalValue : ℚ := ∑ i, ∑ c, I.profit i * x i c

structure Fractional : Prop where
  positive : ∀ c, 0 < w c
  nonneg : ∀ i c, 0 ≤ x i c
  unit : ∀ i, ∑ c, x i c ≤ 1
  small : ∀ i c, 0 < x i c → I.height i ≤ delta η * w c
  load : ∀ c t, ∑ i, x i c * demand I t i ≤ w c

def assigned (f : ι → Option κ) : Finset ι := univ.filter fun i => (f i).isSome

def retain (f : ι → Option κ) (i : ι) : Option κ :=
  match f i with
  | none => none
  | some c =>
    if load (demand I (I.start i)) (some c) f ≤ (1-6*η)*w c then some c else none

def rewardAt (f : ι → Option κ) (i : ι) (c : κ) : ℚ :=
  if f i = some c then light (demand I (I.start i)) (some c) (w c) η f else 0

omit [DecidableEq ι] [Fintype κ] in
theorem retain_iff (f : ι → Option κ) (i : ι) (c : κ) :
    retain I w η f i = some c ↔ f i = some c ∧
      load (demand I (I.start i)) (some c) f ≤ (1-6*η)*w c := by
  cases h : f i with
  | none => simp [retain,h]
  | some d =>
    by_cases hc : d = c
    · subst d
      simp [retain,h]
    · simp [retain,h,hc]

omit [DecidableEq ι] in
theorem retain_value (f : ι → Option κ) :
    I.value (assigned (retain I w η f)) =
      ∑ i, ∑ c, I.profit i * rewardAt I w η f i c := by
  rw [Instance.value,assigned,sum_filter]
  apply sum_congr rfl
  intro i _
  have he (c : κ) : rewardAt I w η f i c =
      if retain I w η f i = some c then 1 else 0 := by
    simp only [rewardAt,light,retain_iff]
    split <;> simp_all
  simp only [he]
  cases retain I w η f i <;> simp [mul_ite]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem assigned_iff (f : ι → Option κ) (i : ι) :
    i ∈ assigned f ↔ ∃ c, f i = some c := by
  simp [assigned,Option.isSome_iff_exists]

omit [Fintype κ] in
theorem retain_load (hw : ∀ c, 0 < w c) (h1 : η ≤ 1/32)
    (f : ι → Option κ) (c : κ) (t : ℚ) :
    load (demand I t) (some c) (retain I w η f) ≤ (1-6*η)*w c := by
  let s := univ.filter fun i => retain I w η f i = some c ∧ I.Active i t
  have hm (i : ι) : i ∈ s ↔ retain I w η f i = some c ∧ I.Active i t := by simp [s]
  have he (i : ι) : contribution (demand I t) (some c) i (retain I w η f) =
      if i ∈ s then I.height i else 0 := by
    simp only [contribution,demand,hm]
    split <;> simp_all
  by_cases hn : s.Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image s I.start hn
    obtain ⟨hc,ha⟩ := (hm j).mp hj
    apply le_trans _ ((retain_iff I w η f j c).mp hc).2
    apply sum_le_sum
    intro i _
    rw [he i]
    split
    · rename_i hi
      obtain ⟨hi',hit⟩ := (hm i).mp hi
      have hfi := ((retain_iff I w η f i c).mp hi').1
      have hact : I.Active i (I.start j) := ⟨hmax i hi,ha.1.trans_lt hit.2⟩
      simp [contribution,demand,hfi,hact]
    · simp only [contribution,demand]
      split <;> [split <;> [exact (I.pos i).le; exact le_rfl]; exact le_rfl]
  · have hs : s = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp only [load,he,hs,notMem_empty,ite_false,sum_const_zero]
    exact mul_nonneg (by linarith) (hw c).le

variable {I w η x}
namespace Fractional

def sample (A : Fractional I w η x) (hη : 0 < η) (h1 : η ≤ 1/32) : Choices ι (Option κ) where
  p i
    | some c => (1-8*η)*x i c
    | none => 1 - (1-8*η) * ∑ c, x i c
  nonneg i o := by
    have hu : 0 ≤ 1-8*η := by linarith
    cases o with
    | some c => exact mul_nonneg hu (A.nonneg i c)
    | none =>
      have h := mul_le_mul_of_nonneg_left (A.unit i) hu
      change 0 ≤ 1 - (1-8*η) * ∑ c, x i c
      linarith
  total i := by
    rw [Fintype.sum_option]
    change 1 - (1-8*η) * ∑ c, x i c + ∑ c, (1-8*η)*x i c = 1
    rw [← mul_sum]
    ring

variable (A : Fractional I w η x) (hη : 0 < η) (h1 : η ≤ 1/32)

omit [DecidableEq ι] [DecidableEq κ] in
theorem sample_pos (i : ι) (c : κ) :
    0 < (A.sample hη h1).p i (some c) ↔ 0 < x i c := by
  change 0 < (1-8*η) * x i c ↔ _
  exact mul_pos_iff_of_pos_left (by linarith)

theorem expected_reward (i : ι) (c : κ) :
    (1-9*η) * x i c ≤ (A.sample hη h1).avg (fun f => rewardAt I w η f i c) := by
  let D := A.sample hη h1
  have hb (j : ι) (hp : 0 < D.p j (some c)) :
      demand I (I.start i) j ≤ η^3 * w c := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (delta_le_cube η) (A.positive c).le)
    have h := A.small j c ((A.sample_pos hη h1 j c).mp hp)
    unfold demand
    split
    · exact h
    · exact (I.pos j).le.trans h
  have hd (j : ι) : 0 ≤ demand I (I.start i) j := by
    unfold demand
    split <;> [exact (I.pos j).le; exact le_rfl]
  have hμ : D.mean (demand I (I.start i)) (some c) ≤ (1-8*η) * w c := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (A.load c (I.start i)) (by linarith : 0 ≤ 1-8*η))
    rw [mean,mul_sum]
    exact le_of_eq (sum_congr rfl fun j _ => mul_assoc _ _ _)
  apply le_trans _ (D.survival _ _ hη (by linarith) (A.positive c) hd hb hμ i)
  change _ ≤ (1-8*η)*x i c*(1-η)
  linarith [mul_nonneg (sq_nonneg η) (A.nonneg i c)]

theorem expected_profit :
    (1-9*η) * fractionalValue I x ≤
      (A.sample hη h1).avg (fun f => I.value (assigned (retain I w η f))) := by
  let D := A.sample hη h1
  simp only [retain_value,fractionalValue,mul_sum]
  rw [D.avg_sum (fun i f => ∑ c, I.profit i * rewardAt I w η f i c)]
  apply sum_le_sum
  intro i _
  rw [D.avg_sum (fun c f => I.profit i * rewardAt I w η f i c)]
  apply sum_le_sum
  intro c _
  rw [D.avg_scale (I.profit i) (fun f => rewardAt I w η f i c),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (A.expected_reward hη h1 i c) (I.profit_nonneg i)

include A hη h1 in
/-- The selected task labels constitute the integral comparison in the
cell lemma. Support containment is valid for each individual pair. -/
theorem thin :
    ∃ f : ι → Option κ,
      (∀ i c, f i = some c → 0 < x i c) ∧
      (∀ c t, Choices.load (demand I t) (some c) f ≤ (1-6*η)*w c) ∧
      (1-9*η) * fractionalValue I x ≤ I.value (assigned f) := by
  obtain ⟨f,hf,hp⟩ := (A.sample hη h1).exists_ge
    (fun f => I.value (assigned (retain I w η f)))
  refine ⟨retain I w η f,?_,retain_load I w η A.positive h1 f,
    (A.expected_profit hη h1).trans hp⟩
  intro i c hi
  have he := ((retain_iff I w η f i c).mp hi).1
  apply (A.sample_pos hη h1 i c).mp
  rw [← he]
  exact hf i

end Fractional
end SAP.Cells
