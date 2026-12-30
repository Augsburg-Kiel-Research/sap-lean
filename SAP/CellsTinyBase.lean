/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTinyFinish
public import SAP.Second

@[expose] public section

/-! Initial table for the second score. On each interval the joint
strip solver receives all tasks fully contained in that interval.
No previously selected tall sequence is an input. -/
namespace SAP.Quantitative.Cutoff
open Slit Cells Finset Tiny.Layer

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    {m : ℕ} (T : Schedule X m)

def seed (l u : ℕ) :=
  X.best (Gap.outputs (trial k X.cap_pos).1 ids hn all (univ.filter (contained T l u)))

omit [Fintype ι] [DecidableEq ι] in
theorem inside_best {U : Finset ι} {b : ℚ} (xs : List (Answer ι))
    (h : ∀ x ∈ xs, Gap.Inside X U b x) : Gap.Inside X U b (X.best xs) := by
  induction xs with
  | nil => exact ⟨X.skip_valid,empty_subset _,by simp [Instance.best,Instance.skip]⟩
  | cons x xs ih =>
    rw [Instance.best,Instance.better]
    split
    · exact ih fun _ he => h _ (List.mem_cons_of_mem _ he)
    · exact h x List.mem_cons_self

def radius := (classes X k ∅).r

omit [Fintype ι] [DecidableEq ι] in
theorem radius_small : 2*radius X k < X.capacity := by
  obtain ⟨hw,_,hl⟩ := residual_bounds X k ∅
  unfold radius
  linarith

theorem seed_valid (a : ℕ) (g : ℤ) :
    Sound T (radius X k) a g (seed X k ids hn all T) := by
  intro l u _ _
  have hx : Gap.Inside X (univ.filter (contained T l u)) (side X k) (seed X k ids hn all T l u) :=
    inside_best X _ (Gap.valid (trial k X.cap_pos).1 ids hn all _)
  have hw : radius X k ≤ side X k := (residual_bounds X k ∅).1
  refine ⟨hx.valid,fun _ hi => (mem_filter.mp (hx.sub hi)).2,?_⟩
  intro i hi h _ p hp
  have h' := hx.range _ hi
  rcases (Tiny.stored (radius_small X k).le (Tiny.member.mp hp).2).2.2 with he | he
  · exact .inl (he.trans (hw.trans h'.1))
  · exact .inr (h'.2.trans ((sub_le_sub_left hw _).trans he))

def payment (P : Classes ι) (i : ι) :=
  ((1-e)^2/2)*cash P.X P.M i + (1-e)^2*cash P.X P.I i

theorem pay_interval (s : Finset ι) (l u : ℕ) :
    let P := classes X k s
    credit T (payment P) l u =
      (1-e)^2*(X.value (P.M.filter (contained T l u))/2 + X.value (P.I.filter (contained T l u))) := by
  dsimp only
  unfold payment
  rw [credit_add,credit_mul,credit_mul]
  dsimp only [classes]
  rw [credit_cash,credit_cash]
  ring

omit [Fintype ι] in
theorem pay_open (s : Finset ι) {y : ι → ℝ} (hy : X.Fits s y) :
    let P := classes X k s
    ∀ i, payment P i ≠ 0 → ∀ j ∈ P.H, ¬X.Meet i j := by
  let P := classes X k s
  intro P' i hi j hj hm
  have h : i ∈ P.M ∨ i ∈ P.I := by
    by_contra! h
    exact hi (show payment P i = 0 by simp [payment,cash,h.1,h.2])
  have hd := (residual_bounds X k s).1.trans_lt (residual_bounds X k s).2.1
  exact Gap.no_mark P hy hd h ⟨j,mem_filter.mpr ⟨hj,hm⟩⟩

theorem seed_score (s : Finset ι) (hs : Retained X k s) {y : ι → ℝ} (hy : X.Fits s y)
    (l u : ℕ) :
    credit T (payment (classes X k s)) l u ≤ X.value (seed X k ids hn all T l u).tasks := by
  let P := classes X k s
  let t := (Gap.central P).filter (contained T l u)
  have ha : t ⊆ univ.filter (contained T l u) := filter_subset_filter _ (subset_univ _)
  have hb : t ⊆ P.rest := (filter_subset _ _).trans (Gap.central_rest P)
  have hc : t ⊆ s := hb.trans (filter_subset _ _)
  have hf : Slit.tiny X (limitHeight X k) t ⊆ P.small := filter_subset_filter _ hb
  obtain ⟨hh,ht⟩ := hypotheses X k s hs
  obtain ⟨b,hb',hv⟩ := Gap.score (trial k X.cap_pos).1 ids hn all _ ha (hy.restrict hc)
    (fun i hi => hh i (hb hi)) (fun i hi => ht i (hf hi))
  have hm : Slit.med X (limitHeight X k) t = P.M.filter (contained T l u) := by
    rw [← Gap.med_eq]
    ext i
    change i ∈ Slit.med P.X P.d t ↔ _
    simp [Slit.med,t,and_assoc,and_left_comm,and_comm]
  have hi : Slit.tiny X (limitHeight X k) t = P.I.filter (contained T l u) := by
    rw [← Gap.tiny_eq]
    ext i
    change i ∈ Slit.tiny P.X P.d t ↔ _
    simp [Slit.tiny,t,and_assoc,and_left_comm,and_comm]
  apply le_trans _ (X.le_best hb')
  rw [pay_interval]
  change (1-12*η)*(X.value (Slit.med X (limitHeight X k) t)/2 +
    (1-e)*X.value (Slit.tiny X (limitHeight X k) t)) ≤ _ at hv
  rw [hm,hi] at hv
  have h₁ : (1-e)^2 ≤ 1-12*η := by norm_num [η,e,n]
  have h₂ : (1-e)^2 ≤ (1-12*η)*(1-e) := by norm_num [η,e,n]
  linarith only [hv,mul_le_mul_of_nonneg_right h₁ (X.value_nonneg (P.M.filter (contained T l u))),
    mul_le_mul_of_nonneg_right h₂ (X.value_nonneg (P.I.filter (contained T l u)))]

end SAP.Quantitative.Cutoff
