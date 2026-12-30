/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OwnerWitness
public import SAP.OwnerPartner
public import SAP.OwnerExtreme

@[expose] public section

/-! The same peak estimate holds when the residuals span arbitrarily
many scales. Three groups, according to the attaining witness, suffice. -/
namespace SAP.Quantitative.Owner.Data
open Finset Price Tiny
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {A i j : ι}
    {t g : ℚ} {u : Finset ι}

theorem group_peak (W : ι → ι) (hg : 0 < g) (hu : u ⊆ Q.S)
    (ht : ∀ i ∈ u, Q.X.Active i t)
    (hw : ∀ i ∈ u, W i ∈ Q.H ∧ Q.X.Meet i (W i) ∧ Q.r (W i) = Q.s i ∧ Q.s i ≤ g)
    (kind : (∀ i ∈ u, Q.past t (W i)) ∨
      (∀ i ∈ u, Q.X.Active (W i) t) ∨ (∀ i ∈ u, Q.future t (W i))) :
    u.sum Q.X.height ≤ (5/2^39)*g := by
  rcases u.eq_empty_or_nonempty with rfl|ne
  · rw [sum_empty]; positivity
  obtain ⟨k,hk,h⟩ := extreme W (fun i hi => ⟨(hw i hi).1,(hw i hi).2.1⟩) ht ne kind
  obtain ⟨hA,_,e,hle⟩ := hw _ hk
  have hh := e.le.trans hle
  have ha := witness_volume hA hh (u := u.filter fun i => W i = W k)
    ((filter_subset _ _).trans hu) (fun _ hi => ht _ (mem_filter.mp hi).1) (by
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      rw [← he]
      exact ⟨(hw _ hi).2.1,(hw _ hi).2.2.1⟩)
  have hb := partner_volume hA hh (u := u.filter fun i => W i ≠ W k)
    ((filter_subset _ _).trans hu) (fun _ hi => h _ (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  rw [← sum_filter_add_sum_filter_not u (fun i => W i = W k) Q.X.height]
  linarith only [ha,hb]

theorem peak (Q : Data ι) (g : ℚ) (hg : 0 < g) (t : ℚ) (u : Finset ι)
    (hu : u ⊆ Q.S) (ht : ∀ i ∈ u, Q.X.Active i t) (hs : ∀ i ∈ u, Q.s i ≤ g) :
    u.sum Q.X.height ≤ (1/2^35)*g := by
  have choose (i : ι) : ∃ A, i ∈ u →
      A ∈ Q.H ∧ Q.X.Meet i A ∧ Q.r A = Q.s i ∧ Q.s i ≤ g := by
    by_cases h : i ∈ u
    · obtain ⟨A,hA,hM,hE⟩ := attainedS (hu h)
      exact ⟨A,fun _ => ⟨hA,hM,hE,hs i h⟩⟩
    exact ⟨i,fun hi => (h hi).elim⟩
  obtain ⟨W,hw⟩ := Classical.skolem.mp choose
  let L := fun i => Q.past t (W i)
  let R := fun i => Q.future t (W i)
  let v := u.filter fun i => ¬L i
  have sub : v ⊆ u := filter_subset _ _
  have parts (r : Finset ι) (h : r ⊆ u) := group_peak W hg (h.trans hu)
    (fun _ hi => ht _ (h hi)) (fun _ hi => hw _ (h hi))
  have hl := parts (u.filter L) (filter_subset _ _) (.inl (fun _ hi => (mem_filter.mp hi).2))
  have hr := parts (v.filter R) ((filter_subset _ _).trans sub)
    (.inr (.inr (fun _ hi => (mem_filter.mp hi).2)))
  have hm := parts (v.filter fun i => ¬R i) ((filter_subset _ _).trans sub)
    (.inr (.inl (fun _ hi => ⟨le_of_not_gt (mem_filter.mp hi).2,
      lt_of_not_ge (mem_filter.mp (mem_filter.mp hi).1).2⟩)))
  have h₁ : (u.filter L).sum Q.X.height + v.sum Q.X.height = u.sum Q.X.height :=
    sum_filter_add_sum_filter_not ..
  have h₂ := sum_filter_add_sum_filter_not v R Q.X.height
  linarith only [h₁,h₂,hl,hr,hm,hg]

end SAP.Quantitative.Owner.Data
