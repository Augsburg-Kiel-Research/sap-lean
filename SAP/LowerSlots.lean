/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Volume
public import SAP.LowerGuards
public import SAP.LowerLayout

@[expose] public section

/-!
# Width and count bounds for a fixed slot of a real SAP packing
-/

namespace SAP.Lower
open Finset

variable {ι : Type} {X : SAP.Instance ι} {s : Finset ι} {y : ι → ℝ}
    {tasks : Finset ι} {time : ℚ} {bottom : ℝ} {n : ℕ}

def gapWidth (n : ℕ) (cells : Finset ℕ) : ℚ :=
  2*cells.sum (initial n)+((cells.card-1 : ℕ) : ℚ)*divider n

theorem gap_width_bound {cells : Finset ℕ} (hn : 0 < n) (hs : cells.card ≤ n)
    (hi : ∀ i ∈ cells, i ≤ n) :
    0 ≤ gapWidth n cells ∧
    gapWidth n cells ≤ 2*cells.card+2*(n : ℚ)^2*delta n+n*divider n := by
  obtain ⟨hd,_,_,_,hp,_⟩ := widths hn
  have hu : cells.sum (initial n) ≤ cells.card*(1+n*delta n) := by
    have hu := sum_le_card_nsmul cells (initial n) (1+n*delta n) (fun i h =>
      add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi i h)) hp.le) 1)
    simpa using hu
  have hl : 0 ≤ cells.sum (initial n) :=
    sum_nonneg fun _ _ => by unfold initial; positivity
  have h₁ := mul_le_mul_of_nonneg_right (show (cells.card : ℚ) ≤ n by exact_mod_cast hs)
    (show 0 ≤ (n : ℚ)*delta n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show ((cells.card-1 : ℕ) : ℚ) ≤ n by
    exact_mod_cast (Nat.sub_le _ _).trans hs) hd.le
  unfold gapWidth
  exact ⟨by positivity,by linarith⟩

theorem replacement_shortfall {rank : ℕ → ℕ} {i : ℕ} (hn : 0 < n) (hr : rank i ≤ n) :
    1 ≤ replacement n rank i + 3*n*delta n := by
  obtain ⟨_,_,hz,he,hp,_⟩ := widths hn
  have hu := mul_le_mul_of_nonneg_right (show (rank i : ℚ) ≤ n by exact_mod_cast hr) hz.le
  have hl := mul_le_mul_of_nonneg_right (show (1 : ℚ) ≤ n by exact_mod_cast hn) hp.le
  have hl' : 0 ≤ (i : ℚ)*delta n := by positivity
  unfold replacement payHeight initial base
  linarith

/-- Count a selector as `D` units, a cell task or reward as one. The set
`short` consists of replacements. Once the heights have been compared
to their unit counts, no information about the addresses is used. -/
theorem slot_count [DecidableEq ι] {cells : Finset ℕ} {short : Finset ι} {units : ι → ℕ}
    (hn : 0 < n) (hs : cells.card ≤ n) (hi : ∀ i ∈ cells, i ≤ n)
    (hy : X.Fits s y) (ht : tasks ⊆ s) (hlive : ∀ i ∈ tasks, X.Active i time)
    (hlo : ∀ i ∈ tasks, bottom ≤ y i)
    (hup : ∀ i ∈ tasks, y i+X.height i ≤ bottom+gapWidth n cells)
    (hshort : short.card ≤ n)
    (hu : ∀ i ∈ tasks, (units i : ℚ) ≤ X.height i + if i ∈ short then 3*n*delta n else 0) :
    tasks.sum units ≤ 2*cells.card := by
  obtain ⟨hw,hbound⟩ := gap_width_bound hn hs hi
  have hvol := slot_volume hy ht hlive hw hlo hup
  refine round_count hn ?_ (hvol.trans hbound)
  have he := sum_le_sum hu
  rw [sum_add_distrib, ← Nat.cast_sum, ← sum_filter, sum_const, nsmul_eq_mul] at he
  have hcard : (tasks.filter fun i => i ∈ short).card ≤ n :=
    (card_le_card (show (tasks.filter fun i => i ∈ short) ⊆ short from
      fun _ h => (mem_filter.mp h).2)).trans hshort
  have hd := (widths hn).2.2.2.2.1
  have hl := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr hcard)
    (show 0 ≤ 3*n*delta n by positivity)
  linarith

end SAP.Lower
