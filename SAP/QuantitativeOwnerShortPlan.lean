/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerCumulative

@[expose] public section

/-!
Ceiling requests whose scale is below the surviving minimum use a uniform assignment.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Event
variable {E : Event Q c} {i j k A B : ι}
variable {Z : Rack} {u : Finset ι}

def claim (E : Event Q c) (i : ι) : ℚ := if E.Fall i then 795/1000 else 66/100

theorem Fall.claim (h : E.Fall i) : E.claim i = 795/1000 := ite_eq_left h
theorem Rise.claim (h : E.Rise i) : E.claim i = 66/100 :=
  ite_eq_right (show ¬E.Fall i from fun hf => h.2.2.2 hf.2)


theorem under_band (hi : E.Rise i) (hl : E.Large i) :
    E.layout.Band i (E.target i) (23/100) (92/100) (!Q.a) := by
  have hh := significant hi.1 hl (hi.significant hl)
  have he := (E.bounds (Data.hard_case hi.1).small).1
  refine ⟨⟨hh.free.1,fun e => by simp at e⟩,
    hh.low.trans ?_,hh.high,hh.close⟩
  linarith only [he]

theorem under_eq (hi : E.Rise i) (he : E.target i ≠ E.w i) :
    Q.M (Q.selected c) i ≤ 1/24*E.target i := by
  have hh := lt_of_le_of_ne (E.bounds (Data.hard_case hi.1).small).2.2.1 he
  unfold target at hh ⊢
  rw [min_eq_right (lt_of_not_ge (fun h => hh.ne (min_eq_left h))).le]
  exact le_of_eq (by ring)

theorem under_plan (hu : ∀ i ∈ u, E.layout.Good Z i)
    (hf : ∀ i ∈ u, E.Rise i ∧ E.Large i ∧ E.target i ≠ E.w i) :
    E.layout.Can Z u E.claim (Z.budget (!Q.a) (195/1000)) := by
  let opts := fun i => Z.cells (!Q.a) (23/100*E.target i) (92/100*E.target i)
  have h (i : ι) (hi : i ∈ u) := under_band (hf i hi).1 (hf i hi).2.1
  have hh := Data.by_size E.L (u := u) (fun i hi => (hu i hi).1) (Q.sub c)
    (K := 1/24) (s := E.target) (by norm_num) (fun _ hi => (E.bounds (hu _ hi).1).1)
    (fun i hi => under_eq (hf i hi).1 (hf i hi).2.2)
  have hy : Z.Plan Q.X u opts E.claim (fun _ => 195/1000) := by
    refine Rack.uniform hh (l := 23/100) (r := 92/100) (m := 140) (q := 68/100)
      (rate := 66/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun i hi => (hf i hi).1.claim)
      (fun i hi => (h i hi).width (hu i hi) (by norm_num)) ?_ (fun _ => by norm_num)
    intro i hi p hp
    obtain ⟨_,hl,hr⟩ := Z.mem.mp hp
    exact ⟨hl,(Z.left_lt p).le.trans hr⟩
  exact hy.on_side (!Q.a) (fun i hi => (h i hi).support (hu i hi))
    (fun _ _ _ hp => (Z.mem.mp hp).1) (Z.budget_nonneg _ (by norm_num))
    (fun _ hp => (Z.budget_eq _ _ _ hp).ge)

end Event
end
end SAP.Quantitative.Owner
