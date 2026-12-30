/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeWeak
public import SAP.CellsFirst

@[expose] public section

/-!
# Quantitative exceptional-task bounds

The two-row conclusion uses the implemented first-score algorithm.
For the remaining exceptional classes we isolate the weak comparison
obligation, preserving the original profile during all reflections.
-/
namespace SAP.Quantitative.Rows
open Finset

variable {ι : Type} [LinearOrder ι]
  {X : Instance ι} {rows : Answer ι} {s : Finset ι} {scale : ℝ}

/-- The weak comparison upper bound in the low-score case. -/
structure Low (X : Instance ι) (rows : Answer ι) (s : Finset ι) (scale : ℝ) : Prop where
  flush : Flush X rows
  disjoint : Disjoint rows.tasks s
  load : Load X rows s
  nonneg : 0 ≤ scale
  lower : 2-E ≤ scale*(X.value rows.tasks : ℝ)
  upper : scale*(X.value rows.tasks : ℝ) ≤ 2+E
  weak : ∀ a u, a ∈ Long.menu X rows (2^27-4) → u ⊆ s → Bands.Offered X rows a u →
    scale*(X.value a.tasks:ℝ) + oneSide*(scale*(X.value u:ℝ)) ≤ 2+E

namespace Low
variable (h : Low X rows s scale)
include h

theorem plain {u : Finset ι} (hu : u ⊆ s) (ho : ∀ i ∈ u, ¬ Opposite X rows i) :
    scale*(X.value u:ℝ) ≤ 4*E/oneSide := by
  obtain ⟨a,v,hm,_,he,hv,hc,hp⟩ := plain_trial h.flush (h.disjoint.mono_right hu) ho
  have hw := h.weak a v (List.mem_append.mpr (Or.inl hm)) (hv.trans hu) hc
  rw [he] at hw
  have hh : (X.value u:ℝ) ≤ 2*(X.value v:ℝ) := by exact_mod_cast hp
  have hm := mul_le_mul_of_nonneg_left hh h.nonneg
  have hl := h.lower
  unfold oneSide at hw ⊢
  linarith only [hm,hw,hl]

theorem long {u : Finset ι} (hu : u ⊆ s)
    (ht : ∀ i ∈ u, 2^27 < (touched X rows i).card) (ho : ∀ i ∈ u, Opposite X rows i) :
    scale*(X.value u:ℝ) ≤ 4*(2*E + 6/spinePeriod)/oneSide := by
  let K := (2:ℕ)^27-4
  have hK : 0 < K := by norm_num [K]
  have hl : ∀ i ∈ u, K+3 < (touched X rows i).card :=
    fun i hi => lt_of_le_of_lt (by norm_num [K]) (ht i hi)
  obtain ⟨a,v,hm,_,_,hv,hc,hp,hk⟩ :=
    Long.comparison h.flush (h.disjoint.mono_right hu) hK hl ho
  have hw := h.weak a v hm (hv.trans hu) hc
  have hh : (X.value u:ℝ) ≤ 4*(X.value v:ℝ) := by exact_mod_cast hp
  have hm := mul_le_mul_of_nonneg_left hh h.nonneg
  have hd := mul_le_mul_of_nonneg_left ((Rat.cast_le (K := ℝ)).mpr hk) h.nonneg
  have hb := h.lower
  norm_num [oneSide,spinePeriod,E,K] at hd hw hb ⊢
  linarith only [hm,hd,hw,hb]

end Low
end SAP.Quantitative.Rows

namespace SAP.Quantitative.Cutoff
open Finset Rows

variable {ι : Type} [LinearOrder ι] [Fintype ι]
  (X : Instance ι) (k : ℕ) (s : Finset ι) (y : ι → ℝ)

omit [Fintype ι] in
theorem small_load (hy : X.Fits s y) :
    Load X (pushed X k s y) (classes X k s).small := by
  have sub : (pushed X k s y).tasks ∪ (classes X k s).small ⊆ s := by
    apply union_subset (fun _ hm => (row_mem X k s y hm).1)
    exact fun _ hm => (mem_filter.mp (mem_filter.mp hm).1).1
  have hd : Disjoint (pushed X k s y).tasks (classes X k s).small :=
    disjoint_left.mpr fun _ hj hi => (mem_filter.mp hi).2 (row_mem X k s y hj).2
  exact Rows.Fits.slack_bound hd ⟨y,hy.restrict sub⟩

theorem row_bounds (h : Retained X k s) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (hi : ids.Nodup) (all : ∀ i, i ∈ ids)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32)
    (low : ∀ a, Covers X s (firstOutputs X k ids hi all) a → a ≤ 2+b) :
    let q := (classes X k s).mass hp
    let r := 3/(X.value s:ℝ)*(X.value (pushed X k s y).tasks:ℝ)
    Flush X (pushed X k s y) ∧ q.M - 6*b ≤ r ∧ 2-E ≤ r ∧ r ≤ 2+E := by
  obtain ⟨hr,hm⟩ := two_rows X k s y h hy hp ids all _
    (first_solve X k ids hi all) hn low
  rw [← div_mul_eq_mul_div] at hm
  refine ⟨hr,hm,?_,medium_upper X k s y hp hn⟩
  have hl := hn.medium.1
  norm_num [b,E] at hl hh hm ⊢
  linarith only [hl,hh,hm]

end SAP.Quantitative.Cutoff
