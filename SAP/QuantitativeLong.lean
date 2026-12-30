/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeLowTall

@[expose] public section

/-!
# Separating the two dangerous neighbors of a long task

Cut every K-th position of the spine, including its leaves. The cheapest
shift costs at most a K-th of the profit. For every task touching more
than K+3 spine tasks, the two dangerous neighbors must be in different
blocks, regardless of the shift. Each block can be reflected freely.
-/
namespace SAP.Quantitative.Rows.Long
open Finset Cells

variable {ι : Type} [LinearOrder ι]
    (X : Instance ι) (rows : Answer ι) (K p : ℕ)

def kept := rows.tasks.filter (fun j => (p+parentIndex X rows j)%K ≠ 0)

def block (j : ι) : Fin (p+rows.tasks.card+1) :=
  ⟨min ((p+parentIndex X rows j)/K) (p+rows.tasks.card),Nat.lt_succ_of_le (min_le_right _ _)⟩

abbrev Color (rows : Answer ι) (p : ℕ) := Fin (p+rows.tasks.card+1) → Bool

def trial (c : Color rows p) :=
  stack X (orient X rows (kept X rows K p) (fun j => c (block X rows K p j)))

def Clear (c : Color rows p) (i : ι) : Prop :=
  ∀ j ∈ (trial X rows K p c).tasks, X.Meet i j →
    (trial X rows K p c).addr j + X.height j ≤ X.capacity - width X rows i

instance (c : Color rows p) (i : ι) : Decidable (Clear X rows K p c i) := by
  unfold Clear; infer_instance

variable {X rows K p} {i j k : ι}

theorem cheapest (X : Instance ι) (rows : Answer ι) (hK : 0 < K) :
    ∃ p ∈ range K, ((K:ℚ)-1)*X.value rows.tasks ≤ (K:ℚ)*X.value (kept X rows K p) := by
  apply exists_le_of_sum_le (show (range K).Nonempty from ⟨0,mem_range.mpr hK⟩)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold kept Instance.value
  simp only [sum_filter]
  rw [sum_comm (s := range K),mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : ((range K).filter (fun p => (p+parentIndex X rows i)%K ≠ 0)).card = K-1 := by
    rw [Phase.rotate_count hK (parentIndex X rows i) (fun k => k ≠ 0)]
    have he : (range K).filter (fun k => k ≠ 0) = (range K).erase 0 := by
      ext k
      simp [and_comm]
    rw [he,card_erase_of_mem (mem_range.mpr hK),card_range]
  rw [hc,Nat.cast_sub hK,Nat.cast_one]

theorem quotient (hr : Flush X rows) (hj : j ∈ spine X rows) (K p : ℕ) :
    (block X rows K p j).val = (p+index X rows j)/K := by
  have hc : index X rows j ≤ rows.tasks.card :=
    card_le_card (fun i hi => spine_mem (mem_filter.mp hi).1)
  simp only [block,self_index hr hj]
  exact min_eq_left ((Nat.div_le_self _ _).trans (Nat.add_le_add_left hc _))

theorem same (hr : Flush X rows) (hj : j ∈ kept X rows K p)
    (hk : k ∈ kept X rows K p) (hm : X.Meet j k) :
    block X rows K p j = block X rows K p k := by
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  rcases index_of_meet hr hj hk hm with he | ⟨hs,ht,he⟩
  · simp [block,he]
  apply Fin.ext
  rw [quotient hr hs,quotient hr ht]
  rw [self_index hr hs] at hj'
  rw [self_index hr ht] at hk'
  rcases he with he | he
  · rw [he,← add_assoc] at hk' ⊢
    rw [Nat.succ_div,ite_eq_right (mt Nat.mod_eq_zero_of_dvd hk'),add_zero]
  · rw [he,← add_assoc] at hj' ⊢
    rw [Nat.succ_div,ite_eq_right (mt Nat.mod_eq_zero_of_dvd hj'),add_zero]

theorem different (hr : Flush X rows) (hK : 0 < K) (p : ℕ)
    (ht : K+3 < (touched X rows i).card)
    (hl : Left X rows i j (width X rows i)) (hu : Right X rows i k (width X rows i))
    (ne : j ≠ k) : block X rows K p j ≠ block X rows K p k := by
  have hb := width_slack X rows i
  have hg := (danger_span hr hb hl hu ne).2.2
  intro he
  have he' := congrArg Fin.val he
  rw [quotient hr (hl.danger.spine_mem hr hb),quotient hr (hu.danger.spine_mem hr hb)] at he'
  have ht' : p+index X rows j+K ≤ p+index X rows k := by omega
  have hdiv := Nat.div_le_div_right (c := K) ht'
  rw [Nat.add_div_right _ hK,he'] at hdiv
  omega

theorem valid (hr : Flush X rows) (K p : ℕ) (c : Color rows p) :
    X.Valid (trial X rows K p c) :=
  (hr.orient (side := fun j => c (block X rows K p j))
    (show kept X rows K p ⊆ rows.tasks from filter_subset _ _)
    (fun _ hj _ hk hm => congrArg c (same hr hj hk hm))).stacked

theorem clear_of (hr : Flush X rows) (c : Color rows p)
    (hl : Left X rows i j (width X rows i)) (hu : Right X rows i k (width X rows i))
    (hj : c (block X rows K p j) = decide (rows.addr j = 0))
    (hk : c (block X rows K p k) = decide (rows.addr k = 0)) :
    Clear X rows K p c i := by
  intro z hz hm
  have hb := width_slack X rows i
  apply hr.offers (side := fun j => c (block X rows K p j))
    (show kept X rows K p ⊆ rows.tasks from filter_subset _ _)
    (fun _ hj _ hk hm => congrArg c (same hr hj hk hm)) hb _ hz hm
  intro w _ hd
  rcases hd.side hb with h | h
  · rw [left_unique hr hb h hl]; exact hj.symm
  · rw [right_unique hr hb h hu]; exact hk.symm

end SAP.Quantitative.Rows.Long
