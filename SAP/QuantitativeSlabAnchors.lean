/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlabSchedule

@[expose] public section

/-!
# Volume recovered at exact right endpoints

Charge each discarded short-window interval to one reserved
interval with at least its height. The schedule table realizes
all reservations on the reference path.
-/
namespace SAP.Quantitative.Trim.Narrow
open Finset Tiny SAP.Quantitative.Trim.Matrix
variable {ι σ W : Type} [LinearOrder ι] [Fintype ι] [DecidableEq σ]
    {D : Survey σ W} {X : Instance ι} {test : Test ι σ} {roof : ℚ} {n : ℤ}
    {a b : σ} {x : W} {L R : ι → ℚ} {s u : Finset ι} {y : ι → ℝ}
    {V : Finset ℚ} {r : ℚ} {k : ℕ}

theorem anchor (h : Comparison D X test roof n a b x L R s y)
    (hv : ∀ i ∈ s, R i ∈ V)
    (hu : u ⊆ s) (hw : ∀ i ∈ u, R i - max (low n) (L i) ≤ 4 * X.height i)
    (hp : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → separate X R i j)
    (hk : u.card ≤ k) (hr : r ≤ high roof n)
    (hf : ∀ i ∈ u, R i ≤ r ∧ (r < roof → R i < r)) :
    let P : Plan ι σ W := ⟨D,X,test,roof,low n,V⟩
    Earn D X test (low n) r (P.table k r) (D.atHeight a b x) (X.value u) := by
  let P : Plan ι σ W := ⟨D,X,test,roof,low n,V⟩
  induction k generalizing r u with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hh : X.value u = 0 := by simp [he,Instance.value]
    rw [hh]
    exact P.skip _ _
  | succ k ih =>
    by_cases hn : u.Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image u R hn
      let v := u.erase i
      have sub : v ⊆ u := erase_subset _ _
      have he (j : ι) (hj : j ∈ v) : R j < R i - X.height i := by
        obtain ⟨ne,hj⟩ := mem_erase.mp hj
        rcases hp j hj i hi ne with he|he
        · exact (lt_add_of_pos_right _ (X.pos j)).trans_le he
        · exact ((hmax _ hj).not_gt (by linarith only [he,X.pos j,X.pos i])).elim
      obtain ⟨hr',ht⟩ := hf _ hi
      have h₀ := sub_le_self (R i) (X.pos i).le
      have hk' : v.card ≤ k := by
        have hlt : v.card < u.card := card_erase_lt_of_mem hi
        omega
      have hv' := ih (u := v) (sub.trans hu) (fun _ hj => hw _ (sub hj))
        (fun _ hj _ ht => hp _ (sub hj) _ (sub ht)) hk' ((h₀.trans hr').trans hr)
        (fun j hj => ⟨(he j hj).le,fun _ => he j hj⟩)
      obtain ⟨hl,_,h₁⟩ := body h (hu hi) (hw _ hi)
      have late : r ≤ roof := hr.trans (min_le_right _ _)
      have h₂ := (h.offers i (hu hi) _ hl ((h₀.trans hr').trans hr)).mpr ⟨h₁,h₀⟩
      have h₃ := (h.offers i (hu hi) _ (hl.trans h₀) (hr'.trans hr)).mpr ⟨h₁.trans h₀,le_rfl⟩
      have h₄ (hh : r < roof) : ¬test i r (D.atHeight a b x r) := by
        intro hs
        exact (ht hh).not_ge ((h.offers _ (hu hi) _ ((hl.trans h₀).trans hr') hr).mp hs).2
      have value : X.value u = X.value v + X.profit i := (sum_erase_add _ X.profit hi).symm
      rw [value]
      exact Plan.take (P := P) (hv _ (hu hi)) hl hr' late h₂ h₃ h₄ hv'
    · have hh : X.value u = 0 := by simp [not_nonempty_iff_eq_empty.mp hn,Instance.value]
      rw [hh]
      exact P.skip _ _

def solve (D : Survey σ W) (X : Instance ι) (test : Test ι σ) (roof : ℚ) (n : ℤ)
    (V : Finset ℚ) :=
  (Plan.mk D X test roof (low n) V).table (Fintype.card ι) (high roof n)

theorem sound (D : Survey σ W) (X : Instance ι) (test : Test ι σ) (roof : ℚ) (n : ℤ)
    (V : Finset ℚ) :
    Sound D X test roof (low n) (high roof n) (solve D X test roof n V) :=
  (Plan.mk D X test roof (low n) V).sound _ _

theorem bound (h : Comparison D X test roof n a b x L R s y)
    (hv : ∀ i ∈ s, R i ∈ V)
    (hu : u ⊆ s) (hw : ∀ i ∈ u, R i - max (low n) (L i) ≤ 4 * X.height i)
    {v : ℚ} (hn : 0 ≤ v) (hp : ∀ i ∈ s, v * X.height i ≤ X.profit i) :
    ∃ p, ((a,b),p) ∈ solve D X test roof n V ∧
      D.pay x + v * u.sum X.height/8 ≤ D.score X p := by
  obtain ⟨z,hz,he,hg⟩ := sparse h hu hw
  have hs := hz.trans hu
  have hf (i : ι) (hi : i ∈ z) : R i ≤ high roof n ∧ (high roof n < roof → R i < high roof n) := by
    obtain ⟨_,hl,hr⟩ := h.reaches _ (hs hi)
    refine ⟨le_min hl.le hr,?_⟩
    intro hh
    rcases min_choice (pow2 (n+1)) roof with h|h
    · exact hl.trans_eq h.symm
    · exact (hh.ne h).elim
  have hh := anchor h hv hs (fun _ hi => hw _ (hz hi)) he (card_le_univ z) le_rfl hf
  have hx : v * z.sum X.height ≤ X.value z := by
    rw [mul_sum]
    exact sum_le_sum (fun i hi => hp _ (hs hi))
  have hl : v * u.sum X.height/8 ≤ X.value z := by
    linarith only [hx,mul_le_mul_of_nonneg_left hg hn]
  exact (hh.mono hl) a b x h.path h.short h.regular (fun _ _ _ => rfl)

end SAP.Quantitative.Trim.Narrow
