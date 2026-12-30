/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerThird

@[expose] public section

/-! # From a single four-bit Taylor estimate to all cube dimensions -/

namespace SAP.Lower
open Finset Cube Sampler
noncomputable section

theorem avg.add {A : Type} [Fintype A] (g f : A → ℝ) :
    (avg fun x => g x + f x) = avg g + avg f := by
  unfold avg
  rw [sum_add_distrib,add_mul]

abbrev Quad := Fin 4 → ℝ

structure Bridge (Q : ℝ → ℝ) (J : Quad → ℝ) (C η : ℝ) : Prop where
  diag : ∀ s, 0 ≤ s → s ≤ 1 → Q s - 4*η ≤ J (fun _ => s)
  prod : ∀ x, (∀ j, 0 ≤ x j ∧ x j ≤ 1) → J x ≤ (∏ j, x j) + 4*η
  localStep : ∀ x d : Quad, (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
    (∀ j b, 0 ≤ x j + chi b*d j ∧ x j + chi b*d j ≤ 1) →
    J x ≤ (avg fun a : Atom => J (fun j => x j + chi (atomBit a j)*d j)) +
      C * ∑ j, |d j|^3

namespace Cube

variable {L : Type} [Fintype L] [DecidableEq L] {J : Quad → ℝ} {Q : ℝ → ℝ} {C η : ℝ}

def tracker (J : Quad → ℝ) (f : Cube L → ℝ) (S : Finset L) : ℝ :=
  avg fun z : L → Atom => J (fun j => project f S (input z j))

theorem tracker_step (hb : Bridge Q J C η) (hC : 0 ≤ C)
    {f : Cube L → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    {S : Finset L} {i : L} (hi : i ∉ S) (h : ℕ) :
    tracker J f S ≤ tracker J f (insert i S) + 8*C*errorTerm h f i := by
  let F := fun (z : L → Atom) => J (fun j => project f (insert i S) (input z j))
  have he : ∀ z : L → Atom, J (fun j => project f S (input z j)) ≤
      (avg fun a => F (Function.update z i a)) + C * ∑ j, |diff f S i (input z j)|^3 := by
    intro z
    have hh := hb.localStep (fun j => project f S (input z j)) (fun j => diff f S i (input z j))
      (fun j => project_bounds hf S _) (fun j b => by
        rw [←project_step f hi]; exact project_bounds hf _ _)
    simpa only [F,input_update,project_step f hi] using hh
  have ha := avg.mono he
  rw [avg.add,avg.update_coord,avg.mul,avg.sum] at ha
  have hl : (∑ j, avg fun z : L → Atom => |diff f S i (input z j)|^3) ≤
      4*(2*errorTerm h f i) := by
    calc
      _ ≤ ∑ _ : Fin 4, 2*errorTerm h f i := by
        refine sum_le_sum fun j _ => ?_
        rw [row_expect j (fun y => |diff f S i y|^3)]
        exact diff_l3 hf hi h
      _ = _ := by simp
  exact ha.trans (add_le_add_right
    ((mul_le_mul_of_nonneg_left hl hC).trans (le_of_eq (by ring))) _)

theorem telescope (hb : Bridge Q J C η) (hC : 0 ≤ C)
    {f : Cube L → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (S : Finset L) (h : ℕ) :
    tracker J f ∅ ≤ tracker J f S + 8*C*(∑ i ∈ S, errorTerm h f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi]
    linarith [tracker_step hb hC hf hi h]

theorem four_compare (hb : Bridge Q J C η) (hC : 0 ≤ C) : FourCompare Q (8*C) η := by
  intro L _ _ h _ f hf
  have hm : 0 ≤ mean f ∧ mean f ≤ 1 :=
    avg.unit fun _ => avg.unit fun _ => hf _
  have hs : tracker J f ∅ = J (fun _ => mean f) := by
    simp only [tracker,project_empty,avg.const]
  have hu : tracker J f univ ≤ reject f + 4*η := by
    unfold tracker reject
    simp only [project_univ]
    have he := avg.mono (fun z : L → Atom =>
      hb.prod (fun j => f (input z j)) (fun _ => hf _))
    rwa [avg.add,avg.const] at he
  have ht := telescope hb hC hf univ h
  simp only [errorTerm,sum_add_distrib,←mul_sum] at ht
  linarith [hb.diag _ hm.1 hm.2]

end Cube
end
end SAP.Lower
