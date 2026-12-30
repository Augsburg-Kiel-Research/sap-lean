/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadFit

@[expose] public section

/-!
# Decreasing-height placement of the reserved jobs
-/
namespace SAP.Quantitative.Trim.Broad
open Finset
variable {ι : Type} [LinearOrder ι] (X : Instance ι) (L R : ι → ℚ)

def largest (s : Finset ι) (h : s.Nonempty) :=
  ((s.sort (· ≤ ·)).argmax X.height).getD (s.min' h)

theorem largest_spec (s : Finset ι) (h : s.Nonempty) :
    largest X s h ∈ s ∧ ∀ j ∈ s, X.height j ≤ X.height (largest X s h) := by
  have hm : largest X s h ∈ (s.sort (· ≤ ·)).argmax X.height := by
    unfold largest
    cases hh : (s.sort (· ≤ ·)).argmax X.height with
    | none => exact (List.ne_nil_of_mem ((mem_sort _).mpr (s.min'_mem h))
        (List.argmax_eq_none.mp hh)).elim
    | some => rfl
  exact ⟨(mem_sort _).mp (List.argmax_mem hm),
    fun _ hj => List.le_of_mem_argmax ((mem_sort _).mpr hj) hm⟩

def take (a : Answer ι) (i : ι) :=
  if h : (choices X L R a i).Nonempty then place a i ((choices X L R a i).min' h) else a

def process : ℕ → Finset ι → Answer ι → Answer ι
  | 0, _, a => a
  | k+1, s, a =>
    if h : s.Nonempty then
      let i := largest X s h
      process k (s.erase i) (take X L R a i)
    else a

def greedy (s : Finset ι) := process X L R s.card s ⟨∅,fun _ => 0⟩

structure Kept (a b : Answer ι) : Prop where
  subset : a.tasks ⊆ b.tasks
  eq : ∀ i ∈ a.tasks, b.addr i = a.addr i

variable {X L R} {s : Finset ι} {a b c : Answer ι} {i : ι} {k : ℕ}

omit [LinearOrder ι] in
theorem Kept.refl (a : Answer ι) : Kept a a := ⟨Subset.refl _,fun _ _ => rfl⟩

omit [LinearOrder ι] in
theorem Kept.trans (h : Kept a b) (g : Kept b c) : Kept a c :=
  ⟨h.subset.trans g.subset,fun i hi => (g.eq i (h.subset hi)).trans (h.eq _ hi)⟩

omit [LinearOrder ι] in
theorem Kept.covered (h : Kept a b) (he : Covered X L R a i) : Covered X L R b i := by
  intro z hl hr
  obtain ⟨j,hj,h₁,h₂⟩ := he z hl hr
  exact ⟨j,h.subset hj,by simpa only [expandL,h.eq j hj] using h₁,
    by simpa only [expandR,h.eq j hj] using h₂⟩

theorem take_spec (ha : Packed X L R a) (hi : i ∉ a.tasks)
    (ht : ∀ j ∈ a.tasks, X.height i ≤ X.height j) (hf : L i + X.height i ≤ R i) :
    let b := take X L R a i
    Packed X L R b ∧ Kept a b ∧ b.tasks ⊆ insert i a.tasks ∧
      (i ∈ b.tasks ∨ Covered X L R b i) := by
  unfold take
  split
  next h =>
    refine ⟨ha.place (mem_filter.mp (min'_mem _ _)).2,
      ⟨subset_insert _ _,fun j hj => ?_⟩,Subset.refl _,Or.inl (mem_insert_self _ _)⟩
    exact ite_eq_right (fun (he : j = i) => hi (he ▸ hj))
  next h =>
    exact ⟨ha,Kept.refl _,subset_insert _ _,Or.inr (failed h hf ht)⟩

theorem process_spec (ha : Packed X L R a) (hd : Disjoint s a.tasks)
    (ht : ∀ i ∈ s, ∀ j ∈ a.tasks, X.height i ≤ X.height j)
    (hf : ∀ i ∈ s, L i + X.height i ≤ R i) (hk : s.card ≤ k) :
    let b := process X L R k s a
    Packed X L R b ∧ Kept a b ∧ b.tasks ⊆ s ∪ a.tasks ∧
      ∀ i ∈ s, i ∈ b.tasks ∨ Covered X L R b i := by
  induction k generalizing s a with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    exact ⟨ha,Kept.refl _,subset_union_right,by simp [he]⟩
  | succ k ih =>
    rw [process]
    split
    next h =>
      let i := largest X s h
      obtain ⟨hi,hm⟩ := largest_spec X s h
      let c := take X L R a i
      obtain ⟨hc,he,hsub,hj⟩ := take_spec ha (disjoint_left.mp hd hi) (ht _ hi) (hf _ hi)
      have hd' : Disjoint (s.erase i) c.tasks := by
        refine disjoint_left.mpr fun j hj' hu => ?_
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj'
        exact disjoint_left.mp hd hj' ((mem_insert.mp (hsub hu)).resolve_left hne)
      have ht' (j : ι) (hj : j ∈ s.erase i) (q : ι) (hq : q ∈ c.tasks) :
          X.height j ≤ X.height q := by
        rcases mem_insert.mp (hsub hq) with rfl|he'
        · exact hm _ (mem_erase.mp hj).2
        · exact ht _ (mem_erase.mp hj).2 _ he'
      have hn : (s.erase i).card ≤ k := by
        have hlt : (s.erase i).card < s.card := card_erase_lt_of_mem hi
        omega
      obtain ⟨hb,hk',hs,hu⟩ := ih hc hd' ht' (fun _ hj => hf _ (mem_erase.mp hj).2) hn
      refine ⟨hb,he.trans hk',?_,?_⟩
      · intro j hj
        rcases mem_union.mp (hs hj) with h₁|h₁
        · exact mem_union_left _ (mem_erase.mp h₁).2
        rcases mem_insert.mp (hsub h₁) with h₂|h₂
        · exact mem_union_left _ (h₂.symm ▸ hi)
        · exact mem_union_right _ h₂
      · intro j hmem
        by_cases he' : j = i
        · subst j
          exact hj.imp (fun hi => hk'.subset hi) hk'.covered
        · exact hu _ (mem_erase.mpr ⟨he',hmem⟩)
    next h =>
      exact ⟨ha,Kept.refl _,subset_union_right,by simp [not_nonempty_iff_eq_empty.mp h]⟩

theorem greedy_spec (hf : ∀ i ∈ s, L i + X.height i ≤ R i) :
    let a := greedy X L R s
    Packed X L R a ∧ a.tasks ⊆ s ∧ ∀ i ∈ s, i ∉ a.tasks → Covered X L R a i := by
  obtain ⟨ha,_,hs,hc⟩ := process_spec (a := ⟨∅,fun _ => 0⟩) ⟨by simp,by simp⟩
    (disjoint_empty_right _) (by simp) hf le_rfl
  exact ⟨ha,by simpa only [union_empty,greedy] using hs,fun i hi hn => (hc i hi).resolve_left hn⟩

end SAP.Quantitative.Trim.Broad
