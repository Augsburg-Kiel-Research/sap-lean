/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsFixedBest

@[expose] public section

/-!
# An unconditional comparison for the fixed-path case of the cell lemma

Compress time by counting task starts strictly before each endpoint.
The cells and their permissions are fixed in advance. The output
works simultaneously for all supported fractional comparisons.
-/

namespace SAP.Cells.Fixed
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] (I : Instance ι)

/-- Equal start times have the same rank. -/
def rank (t : ℚ) := (univ.filter fun i => I.start i < t).card

omit [DecidableEq ι] in
theorem rank_mono {t u : ℚ} (h : t ≤ u) : rank I t ≤ rank I u :=
  card_le_card fun _ hi => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hi).2.trans_le h⟩

omit [DecidableEq ι] in
theorem rank_lt (i : ι) {t : ℚ} : rank I (I.start i) < rank I t ↔ I.start i < t := by
  constructor
  · intro h
    exact lt_of_not_ge fun he => not_lt_of_ge (rank_mono I he) h
  · intro h
    apply card_lt_card
    refine ⟨fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans h⟩,?_⟩
    intro he
    exact lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ _,h⟩))).2

omit [DecidableEq ι] in
def schedule (ids : List ι) (hn : ids.Nodup) (hs : ∀ i, i ∈ ids) :
    Schedule I (Fintype.card ι) where
  first i := rank I (I.start i)
  last i := rank I (I.stop i) - 1
  length i := Nat.le_sub_one_of_lt ((rank_lt I i).mpr (I.valid i))
  ends i := by
    have hu : rank I (I.stop i) ≤ Fintype.card ι := card_le_univ _
    have hl := (rank_lt I i).mpr (I.valid i)
    omega
  starts i j := by
    have h := (rank_lt I i).mpr (I.valid i)
    rw [show rank I (I.start i) ≤ rank I (I.start j) ↔ I.start i ≤ I.start j from
        le_iff_le_iff_lt_iff_lt.mpr (rank_lt I j),
      show rank I (I.start j) ≤ rank I (I.stop i) - 1 ↔ rank I (I.start j) < rank I (I.stop i)
        by omega,rank_lt]
    rfl
  ids := ids.mergeSort fun i j => decide (rank I (I.start j) ≤ rank I (I.start i))
  nodup := (List.mergeSort_perm _ _).nodup_iff.mpr hn
  all i := List.mem_mergeSort.mpr (hs i)
  sorted := by
    let le := fun i j => decide (rank I (I.start j) ≤ rank I (I.start i))
    have ht : ∀ i j k, le i j → le j k → le i k := by
      simp only [le,decide_eq_true_eq]
      exact fun _ _ _ a b => b.trans a
    have hc : ∀ i j, (le i j || le j i) = true := by
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    exact (List.pairwise_mergeSort ht hc ids).imp fun e => of_decide_eq_true e

variable {I} {m k : ℕ}

def setup (T : Schedule I m) (w : Fin k → ℚ) (permit : ι → Fin k → Bool)
    (hw : ∀ c, 0 < w c) (ε : ℚ) (he : 0 < ε) (he' : ε ≤ 1) :
    Config I m k where
  T := T
  η := ε/32
  P := 0
  N := 2+Fintype.card ι+m+k
  width := w
  permit := permit
  positive := hw
  accuracy := by linarith
  upper := by linarith
  price := le_rfl
  slots := by omega
  padded := by omega

omit [Fintype ι] [DecidableEq ι] in
theorem state_bound (C : Config I m k) :
    C.states.length ≤ 1 +
      ((2*(⌈1/C.η⌉₊*C.N))^(2*⌈16/C.η^2⌉₊) * 2 * (C.N+1))^k := by
  rw [Config.states,List.length_cons,List.length_map,Nat.add_comm]
  exact Nat.add_le_add_left (Scale.polynomial C.accuracy
    (by linarith [C.upper] : C.η ≤ 1) C.padded C.slots k) _

theorem fixed_path (T : Schedule I m) (lo w : Fin k → ℚ) (permit : ι → Fin k → Bool)
    (hw : ∀ c, 0 < w c) (ε : ℚ) (he : 0 < ε) (he' : ε ≤ 1) (tag : ι ↪ ℕ)
    (hlo : ∀ c, 0 ≤ lo c) (htop : ∀ c, lo c + w c ≤ I.capacity)
    (hsep : ∀ c d, c ≠ d → lo c + w c ≤ lo d ∨ lo d + w d ≤ lo c) :
    let C := setup T w permit hw ε he he'
    let f := Config.assigns C.best.witness
    let s := C.best.answer
    (∃ y : ι → ℚ, I.Fits s (fun i => (y i : ℝ)) ∧
      (∀ i c, f i = some c → permit i c = true ∧ lo c ≤ y i ∧ y i + I.height i ≤ lo c + w c) ∧
      (let groups := members f
       fillAll (ε/32,(List.finRange k).map (fun c =>
        ((lo c,w c),(groups c).map (DSA.Machine.Boxing.item I.toInstance tag)))) =
        (List.finRange k).map (fun c => (groups c).map (fun i => (tag i,y i))))) ∧
    ∀ x, Fractional I w (ε/32) x → (∀ i c, 0 < x i c → permit i c = true) →
      (1-ε)*fractionalValue I x ≤ I.value s := by
  let C := setup T w permit hw ε he he'
  have hw' : C.best.width = w := C.best_parameters.1
  have hp' : C.best.permit = permit := C.best_parameters.2.1
  have he'' : C.best.η = ε/32 := C.best_parameters.2.2.1
  constructor
  · have h := C.best.fit lo tag hlo (by rw [hw']; exact htop) (by rw [hw']; exact hsep)
    rw [hw',hp',he''] at h
    exact h
  · intro x A allow
    have h := C.best_approx A allow (by simp only [C,setup]; omega)
      (by simp only [C,setup]; omega)
    have hmul := mul_le_mul_of_nonneg_right
      (show 1-ε ≤ 1-11*C.η by simp only [C,setup]; linarith) (fractionalValue_nonneg A)
    exact hmul.trans h

end SAP.Cells.Fixed
