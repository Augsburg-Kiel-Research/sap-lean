/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepMerge

@[expose] public section

/-! The sweep at fixed rational labels. A quadratic list contains all ranks needed by a comparison. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (R : ℚ)

def scalars := insert R (((univ : Finset ι).image (r X)) ∪
  ((univ ×ˢ univ).image (fun z : ι × ι => r X z.1 - X.height z.2)))
def ranks (a : ℕ) := (scalars X R).image (Palette.rank a)
def indices (a : ℕ) := (ranks X R a).sort (· ≤ ·)

omit [DecidableEq ι] in
theorem number (a : ℕ) :
    (indices X R a).length ≤ 1 + (Fintype.card ι + Fintype.card ι * Fintype.card ι) := by
  rw [indices,length_sort]
  apply card_image_le.trans
  apply (card_insert_le _ _).trans
  rw [Nat.add_comm]
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans_eq card_univ)
    (card_image_le.trans_eq (by rw [card_product,card_univ]))

open Cutoff (radius radius_small)
variable (L : Scene ι) (k : ℕ) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (a : ℕ)

def gap := X.best (Cutoff.gapAnswers X k ids hn all L.H)

theorem gap_ok : L.Center X (radius X k) (L.gap X k ids hn all) := by
  have claim (bs : List (Answer ι)) (h : ∀ b ∈ bs, L.Center X (radius X k) b) :
      L.Center X (radius X k) (X.best bs) := by
    induction bs with
    | nil => exact ⟨X.skip_valid,by simp [Instance.best,Instance.skip],
        by simp [Instance.best,Instance.skip]⟩
    | cons b bs ih =>
      rw [Instance.best,Instance.better]
      split
      · exact ih fun _ he => h _ (List.mem_cons_of_mem _ he)
      exact h b List.mem_cons_self
  exact claim _ fun _ hb => center_gap hb

def stage (g : ℤ) := L.single (Fixed.schedule X ids hn all) (radius_small X k).le a g

def solve := assemble (L.core X (L.gap X k ids hn all)) (L.stage X k ids hn all a)
  (indices X (radius X k) a)

theorem solve_spec (h : L.Feasible X (radius X k)) :
    let b := L.solve X k ids hn all a
    X.Valid b ∧ X.value b.tasks =
      X.value L.H + X.value L.F + X.value (L.gap X k ids hn all).tasks +
      ∑ g ∈ ranks X (radius X k) a, X.value (L.stage X k ids hn all a g).tasks := by
  obtain ⟨hv,_,he⟩ := assemble_correct (radius_small X k).le h
    (L.gap_ok X k ids hn all) (f := L.stage X k ids hn all a)
    (fun g => L.single_valid _ _ a g) (sort_nodup (ranks X (radius X k) a) (· ≤ ·))
  rw [sort_toFinset] at he
  exact ⟨hv,he⟩

end Scene
end SAP.Quantitative.Saturation
