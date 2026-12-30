/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadTable

@[expose] public section

/-!
# Comparing one color with a dissection

A largest cell partitions the remaining tasks among five smaller
subproblems. The width bound for the middle child accounts for
its own subproblem and the new local reservations together.
-/
namespace SAP.Quantitative.Trim.Broad.Trial
open Finset
variable {ι σ W : Type} [Fintype ι] (T : Trial ι σ W) (G : Grid)
    (read : ℚ → σ) (C : ι → Cell) (s : Finset ι)

def score := s.sum (coupon T.X T.j)
def region (l r : ℚ) := s.filter (fun i => (C i).inRange l r)
def same (Q : Cell) := s.filter (fun i => C i = Q)
def locals (Q : Cell) := T.localJobs Q (read Q.l) (read Q.s) (read Q.t) (read Q.r)

structure Claim : Prop where
  listed : ∀ i ∈ s, C i ∈ G.cells
  aligned : ∃ m c, ∀ i ∈ s, m ≤ (C i).n ∧ Cell.color m (C i) = c
  cap : T.score s ≤ budget ι
  room : ∀ Q : Cell, ∀ u ⊆ s, (∀ i ∈ u, (C i).inRange Q.l Q.r) →
    T.score u * T.unit ≤ Q.t - Q.s
  accepts : ∀ i ∈ s, i ∈ (T.locals read (C i)).jobs

variable {T G read C s} {u : Finset ι} {l r : ℚ} {Q : Cell}

theorem Claim.restrict (h : T.Claim G read C s) (hu : u ⊆ s) : T.Claim G read C u := by
  obtain ⟨m,c,hc⟩ := h.aligned
  exact ⟨fun _ hi => h.listed _ (hu hi),⟨m,c,fun _ hi => hc _ (hu hi)⟩,
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.zero_le _)).trans h.cap,
    fun Q z hz => h.room Q z (hz.trans hu),fun _ hi => h.accepts _ (hu hi)⟩

theorem Claim.local_score (h : T.Claim G read C s) :
    T.score (same C s Q) ≤ T.score (T.locals read Q).jobs := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro i hi
  obtain ⟨hs,he⟩ := mem_filter.mp hi
  rw [← he]
  exact h.accepts _ hs

theorem Claim.middle [LinearOrder ι] (h : T.Claim G read C s) (Q : Cell) :
    (T.score (region C s Q.s Q.t) + T.score (same C s Q) : ℕ) * T.unit ≤ Q.t-Q.s := by
  have hd : Disjoint (region C s Q.s Q.t) (same C s Q) := by
    refine disjoint_left.mpr fun i hi hu => ?_
    have he := (mem_filter.mp hi).2.1
    rw [(mem_filter.mp hu).2] at he
    exact Q.ls.not_ge he
  unfold score
  rw [← sum_union hd]
  apply h.room Q _ (union_subset (filter_subset _ _) (filter_subset _ _))
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · have hh := (mem_filter.mp hi).2
    exact ⟨Q.ls.le.trans hh.1,hh.2.trans Q.tr.le⟩
  · rw [(mem_filter.mp hi).2]
    exact ⟨le_rfl,le_rfl⟩

omit [Fintype ι] in
theorem smaller {i : ι} (hi : i ∈ s) (hh : ¬(C i).inRange l r) :
    (region C s l r).card < s.card := by
  exact card_lt_card ⟨filter_subset _ _,fun h => hh (mem_filter.mp (h hi)).2⟩

theorem Claim.cover (h : T.Claim G read C s) (hr : ∀ i ∈ s, (C i).inRange l r)
    {i : ι} (hi : i ∈ s) (hm : ∀ j ∈ s, (C j).n ≤ (C i).n) :
    let Q := C i
    T.score s ≤ T.score (region C s l Q.l) +
      (T.score (region C s Q.l Q.s) + (T.score (region C s Q.s Q.t) +
       T.score (same C s Q)) + T.score (region C s Q.t Q.r) +
       T.score (region C s Q.r r)) := by
  obtain ⟨m,c,hc⟩ := h.aligned
  dsimp only [score,region,same]
  simp only [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hh := Cell.divide (hm j hj) (hc j hj).1 ((hc i hi).2.trans (hc j hj).2.symm)
  rcases hh with he|he|he|he|he|he
  · rw [ite_eq_left he]; omega
  · rw [ite_eq_left (show (C j).inRange l (C i).l from ⟨(hr j hj).1,he⟩)]; omega
  · rw [ite_eq_left (show (C j).inRange (C i).r r from ⟨he,(hr j hj).2⟩)]; omega
  · rw [ite_eq_left he]; omega
  · rw [ite_eq_left he]; omega
  · rw [ite_eq_left he]; omega

end SAP.Quantitative.Trim.Broad.Trial
