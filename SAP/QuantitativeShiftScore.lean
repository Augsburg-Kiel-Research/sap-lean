/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativePhases

@[expose] public section

/-!
# The first-moment comparison from concrete row placements

The averaging calculation uses all phases. Its conclusion specifies
a valid rational packing of the surviving medium tasks, with every
task contributing to the small-task score guaranteed a free ceiling
interval at least as wide as its original minimum slack.
-/
namespace SAP.Quantitative.Rows.Phase
open Finset Shifts

variable {ι : Type} [LinearOrder ι]
  {X : Instance ι} {rows : Answer ι} {K : ℕ}

theorem row_sum (X : Instance ι) (rows : Answer ι) (hK : 0 < K) (scale : ℝ) :
    (∑ p ∈ range (2*K), scale*(X.value (trial X rows K p).tasks:ℝ)) =
      (2*(K:ℝ)-2)*(scale*(X.value rows.tasks:ℝ)) := by
  rw [← mul_sum, mul_left_comm]
  congr 1
  change (∑ p ∈ range (2*K), (X.value (keep X rows K p):ℝ)) = _
  unfold keep Instance.value
  simp only [Rat.cast_sum,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [apply_ite Rat.cast,Rat.cast_zero]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : ((range (2*K)).filter
        (fun p => survives K (residue K p (parentIndex X rows i)))).card = 2*K-2 :=
    (rotate_count (show 0 < 2*K by omega) (parentIndex X rows i)
      (survives K)).trans (survives_count hK)
  rw [hc,Nat.cast_sub (by omega : 2 ≤ 2*K),Nat.cast_mul,Nat.cast_ofNat]

def clearSet (X : Instance ι) (rows : Answer ι) (s : Finset ι) (K p : ℕ) :=
  s.filter (Clear X rows K p)

theorem clear_sum {s : Finset ι} {profit : ι → ℝ}
    (hr : Flush X rows) (hK : 0 < K)
    (hp : ∀ i ∈ s, 0 ≤ profit i) (ho : ∀ i ∈ s, Opposite X rows i)
    (ht : ∀ i ∈ s, (touched X rows i).card ≤ K) :
    tail s profit (fun i => (touched X rows i).card) ≤
      ∑ p ∈ range (2*K), ∑ i ∈ clearSet X rows s K p, profit i := by
  unfold clearSet tail
  simp only [sum_filter]
  rw [sum_comm (s := range (2*K))]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm (profit i)]
  apply mul_le_mul_of_nonneg_right _ (hp i hi)
  have hc := clear_count hr hK (ho i hi) (ht i hi)
  apply max_le _ (Nat.cast_nonneg _)
  have h : (touched X rows i).card ≤
      ((range (2*K)).filter (fun p => Clear X rows K p i)).card + 4 := by omega
  apply sub_le_iff_le_add.mpr
  exact_mod_cast h

theorem exists_trial {s : Finset ι} {profit : ι → ℝ} (scale : ℝ)
    (hr : Flush X rows) (hK : 0 < K)
    (hp : ∀ i ∈ s, 0 ≤ profit i) (ho : ∀ i ∈ s, Opposite X rows i)
    (ht : ∀ i ∈ s, (touched X rows i).card ≤ K) :
    ∃ p ∈ range (2*K),
      (2*(K:ℝ)-2)*(scale*(X.value rows.tasks:ℝ)) +
        (99/100)*tail s profit (fun i => (touched X rows i).card) ≤
      (2*(K:ℝ))*(scale*(X.value (trial X rows K p).tasks:ℝ) +
        (99/100)*∑ i ∈ clearSet X rows s K p, profit i) := by
  apply exists_le_of_sum_le (show (range (2*K)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_add_distrib, row_sum X rows hK, ← mul_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (clear_sum hr hK hp ho ht) (by norm_num)) _

theorem shift_score {q : Mass} {t : Leaves ι q} (scale : ℝ)
    (hr : Flush X rows)
    (hv : scale*(X.value rows.tasks:ℝ) = t.rows) (hup : t.rows ≤ 2+E)
    (ho : ∀ i ∈ t.s, Opposite X rows i)
    (he : ∀ i ∈ t.s, t.touches i = (touched X rows i).card)
    (ht : ∀ i ∈ t.s, t.touches i ≤ 2^27) :
    ∃ p ∈ range (2*(2^27)), t.shiftScore ≤
      scale*(X.value (trial X rows (2^27) p).tasks:ℝ) +
        (99/100)*∑ i ∈ clearSet X rows t.s (2^27) p, t.profit i := by
  have h' : ∀ i ∈ t.s, (touched X rows i).card ≤ 2^27 :=
    fun i hi => (he i hi).symm.trans_le (ht i hi)
  obtain ⟨p,hp,h⟩ := exists_trial scale hr (by positivity) t.nonneg ho h'
  have eq : tail t.s t.profit (fun i => (touched X rows i).card) =
      tail t.s t.profit t.touches :=
    sum_congr rfl fun i hi => by rw [he i hi]
  rw [eq,hv] at h
  refine ⟨p,hp,?_⟩
  norm_num [Leaves.shiftScore,spinePeriod,E] at h hup ⊢
  linarith only [h,hup]

end SAP.Quantitative.Rows.Phase
