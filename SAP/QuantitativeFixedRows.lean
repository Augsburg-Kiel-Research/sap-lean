/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeWeakTrials

@[expose] public section

/-!
# Low-tall gain for supplied flush rows

For a fixed choice of the two rows, the trials depend only on the
instance and the rows. All comparisons with small tasks are internal
to the proof. In particular, the algorithm needs no information
about which small tasks touch the edges or the dangerous neighbors.
-/
namespace SAP.Quantitative.Cutoff
open Finset Rows
attribute [local irreducible] direct weakMenu firstOutputs

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : Instance ι) (k : ℕ) {m : ℕ} (T : Cells.Schedule X m)

def fixedRows (rows : Answer ι) :=
  X.better (X.best (weakMenu T rows (2^27-4))) (direct X k T rows)

theorem fixedRows_valid {rows : Answer ι} (hr : Flush X rows)
    (hd : Disjoint rows.tasks (smallInput X k)) : X.Valid (fixedRows X k T rows) := by
  rw [fixedRows,Instance.better]
  split
  · rw [direct,Instance.better]
    split
    · exact fullTrial_valid _ hr hd
    · exact (Runs.solve_spec T hr.valid hd).1
  · exact weak_valid T hr _

variable (s : Finset ι) (y : ι → ℝ)

theorem fixedRows_gain (h : Retained X k s) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (hi : ids.Nodup) (all : ∀ i, i ∈ ids)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32)
    (low : ∀ a, Covers X s (firstOutputs X k ids hi all) a → a ≤ 2+b) :
    (2+b)*(X.value s:ℝ) < 3*(X.value (fixedRows X k T (pushed X k s y)).tasks:ℝ) := by
  rw [fixedRows]
  apply combine_gain X s _ _ hp
  intro hl
  obtain ⟨hr,hm,_⟩ := row_bounds X k s y h hy hp ids hi all hn hh low
  obtain ⟨ht,hb,hw⟩ := weak_low T hr _ (div_nonneg (by norm_num) (Rat.cast_nonneg.mpr hp.le)) hl
  have he := exterior_loss X k s y hy hp hn hh hm ht hb
  exact direct_gain X k s y T h hy hp ids hi all hn hh low he
    (fun a u ha hu => hw a u ha ((small_load X k s y hy).restrict hu))

theorem fixedRows_surplus (h : Retained X k s) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (hi : ids.Nodup) (all : ∀ i, i ∈ ids)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32) :
    ∃ score, Covers X s (fixedRows X k T (pushed X k s y) ::
      firstOutputs X k ids hi all) score ∧ 2+b < score := by
  by_contra! low
  have h₁ : ∀ a, Covers X s (firstOutputs X k ids hi all) a → a ≤ 2+b := by
    rintro a ⟨b,hb,he⟩
    exact low a ⟨b,List.mem_cons_of_mem _ hb,he⟩
  have hg := fixedRows_gain X k T s y h hy hp ids hi all hn hh h₁
  have hf : 0 < 2^16*f := by norm_num [f]
  exact (low (2+b+2^16*f) ⟨_,List.mem_cons_self,by rw [add_sub_cancel_right]; exact hg.le⟩).not_gt
    (lt_add_of_pos_right _ hf)

end SAP.Quantitative.Cutoff
