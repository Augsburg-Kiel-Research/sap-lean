/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ContactClass

@[expose] public section

namespace SAP.Contact
open Finset
variable {ι : Type} {X : Instance ι} {s u : Finset ι} {y : ι → ℝ}
    {r τ γ : ℚ} {K : ℕ}

def Trim (X : Instance ι) (u : Finset ι) (y : ι → ℝ) (τ γ : ℚ) (K : ℕ) :=
  ∃ t ⊆ u, Short (edge X t y τ) K ∧ (1-γ)*X.value u ≤ X.value t

theorem Trim.restrict (h : Trim X u y τ γ K) (hn : Narrow X s y r τ u) :
    ∃ t ⊆ u, Band X s y r τ K t ∧ (1-γ)*X.value u ≤ X.value t := by
  obtain ⟨t,hs,hk,hv⟩ := h
  exact ⟨t,hs,⟨hs.trans hn.sub,fun i hi => hn.near i (hs hi),
    fun i hi => hn.tight i (hs hi),hk⟩,hv⟩

/-- Average a finite distribution of contact deletions. -/
theorem trim_of_distribution {α : Type} (A : Finset α) (w : α → ℚ) (t : α → Finset ι)
    (hw : ∀ a ∈ A, 0 ≤ w a) (one : A.sum w = 1)
    (sub : ∀ a ∈ A, t a ⊆ u) (depth : ∀ a ∈ A, Short (edge X (t a) y τ) K)
    [DecidableEq ι] (survive : ∀ i ∈ u, 1-γ ≤ ∑ a ∈ A, if i ∈ t a then w a else 0) :
    Trim X u y τ γ K := by
  have avg : (1-γ)*X.value u ≤ ∑ a ∈ A, w a*X.value (t a) := by
    rw [Instance.value,mul_sum]
    apply le_trans (b := ∑ i ∈ u, (∑ a ∈ A, if i ∈ t a then w a else 0)*X.profit i)
    · exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (survive i hi) (X.profit_nonneg i))
    · simp only [sum_mul]
      rw [sum_comm]
      apply sum_le_sum
      intro a ha
      rw [Instance.value,mul_sum]
      have he : u.filter (· ∈ t a) = t a := by
        ext i
        exact mem_filter.trans ⟨And.right,fun h => ⟨sub a ha h,h⟩⟩
      conv_rhs => rw [← he,sum_filter]
      simp only [ite_mul,zero_mul]
      exact le_rfl
  by_contra h
  have lt : ∑ a ∈ A, w a*X.value (t a) < ∑ a ∈ A, w a*((1-γ)*X.value u) := by
    have pos : ∃ a ∈ A, 0 < w a := by
      by_contra! h'
      have := sum_nonpos h'
      linarith
    have h' (a) (ha : a ∈ A) : X.value (t a) < (1-γ)*X.value u :=
      lt_of_not_ge fun he => h ⟨t a,sub a ha,depth a ha,he⟩
    obtain ⟨a,ha,hwa⟩ := pos
    exact sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left (h' b hb).le (hw b hb))
      ⟨a,ha,mul_lt_mul_of_pos_left (h' a ha) hwa⟩
  rw [←sum_mul,one,one_mul] at lt
  exact lt.not_ge avg

variable [DecidableEq ι] {P : Classes ι} {q : ℕ}

theorem third (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (hd : P.r < P.d) (hd' : 0 < P.d) (hm : P.d + P.r ≤ P.X.capacity)
    (hq : P.X.capacity ≤ q*P.d) (ht : 0 < P.τ) (hg : 0 ≤ γ)
    (ids : List ι) (all : ∀ i, i ∈ ids)
    (left : Trim P.X (low P y) y P.τ γ K)
    (right : Trim P.X (high P y) (reflect P.X y) P.τ γ K) :
    let S := positions P.τ (ids.map P.X.height) K
    ∃ (l u : Finset ι) (a : Answer ι),
      l ⊆ low P y ∧ u ⊆ high P y ∧
      Listing P.X (large P) l u P.r S (largeList P.X P.d ids S q) a ∧
      (1-γ)*P.rowC ≤ P.X.value a.tasks := by
  obtain ⟨hl,hu⟩ := sides hy hr ht
  obtain ⟨l,ls,hL,lv⟩ := left.restrict hl
  obtain ⟨u,us,hU,uv⟩ := right.restrict hu
  obtain ⟨hb,big,v⟩ := large_spec hm
  obtain ⟨a,ha⟩ := together hy hr hd hd' hq ht ids all hb big hL hU
  refine ⟨l,u,a,ls,us,ha,?_⟩
  have dl : Disjoint (large P) l :=
    disjoint_left.mpr fun _ h h' => apart h (mem_filter.mp (ls h')).1
  have du : Disjoint (large P ∪ l) u := by
    apply disjoint_left.mpr
    intro i hi hu'
    obtain ⟨hj,hn⟩ := mem_filter.mp (us hu')
    exact (mem_union.mp hi).elim (fun h => apart h hj) (fun h => hn (mem_filter.mp (ls h)).2)
  have he : P.X.value a.tasks = P.X.value (large P)+P.X.value l+P.X.value u := by
    rw [ha.tasks,Instance.value,sum_union du,sum_union dl]
    rfl
  rw [he,Classes.rowC]
  have hs := small_value P y
  rw [← v,← hs]
  linarith only [lv,uv,mul_nonneg hg (P.X.value_nonneg (large P))]

end SAP.Contact
