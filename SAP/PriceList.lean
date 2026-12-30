/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceSize
public import SAP.PriceRun

@[expose] public section

/-! Every selected mark and every task charged to it occur in the
finite series supplied to the dynamic program. -/
namespace SAP.Quantitative.Price.Layer
open Cells Finset

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (V : Plan) (R : ℚ) (r : ℕ)

def indices :=
  ((Icc (-(extent T V:ℤ)) (extent T V:ℤ)).filter
    fun k => V.phase k = r ∧ 4*K*V.scale k ≤ R).sort (· ≤ ·)

theorem series : Series V R r (indices T V R r) := by
  let S := (Icc (-(extent T V:ℤ)) (extent T V:ℤ)).filter
    fun k => V.phase k = r ∧ 4*K*V.scale k ≤ R
  change Series V R r (S.sort (· ≤ ·))
  exact ⟨((S.pairwise_sort (· ≤ ·)).and (List.nodup_iff_pairwise_ne.mp
    (sort_nodup _ _))).imp fun h => lt_of_le_of_ne h.1 h.2,
    fun _ hi => (mem_filter.mp (mem_sort _ |>.mp hi)).2.1,
    fun _ hi => (mem_filter.mp (mem_sort _ |>.mp hi)).2.2⟩

theorem length_le : (indices T V R r).length ≤ 2*extent T V + 1 := by
  rw [indices,length_sort]
  refine (card_filter_le _ _).trans ?_
  rw [Int.card_Icc]
  omega

variable {P : Classes ι} [DecidableEq ι] (T : Schedule P.X m)
    {V R r} {y : ι → ℝ} {D : ι → Bool} {a : Bool} {U : Finset ι}

theorem included (hy : P.X.Fits P.s y) (hu : U ⊆ (graph P y D V.δ).left a)
    (hr : 4*K*P.r ≤ R) {j : ι} (hj : j ∈ marks P V y a U r) :
    picked P V y a r j ∈ indices T V R r := by
  obtain ⟨ht,hc⟩ := marked hy hu hj
  rw [indices,mem_sort]
  exact mem_filter.mpr ⟨has_index T V (i := j) hc.residual hc.cap,hc.phase,
    (mul_le_mul_of_nonneg_left (hc.residual.trans (Classes.mem_tall ht).2)
      (by linarith only [kp] : (0:ℚ) ≤ 4*K)).trans hr⟩

theorem included_small (hy : P.X.Fits P.s y) (hu : U ⊆ (graph P y D V.δ).left a)
    (hr : 4*K*P.r ≤ R) {i : ι} {t : ℕ} (hi : i ∈ keeps P V y D a U r t) :
    level P V y a U r i ∈ indices T V R r := by
  obtain ⟨j,hj,he⟩ := least (kept hi).1
  rw [← he]
  exact included T hy hu hr (mem_inter.mp hj).2

end SAP.Quantitative.Price.Layer
