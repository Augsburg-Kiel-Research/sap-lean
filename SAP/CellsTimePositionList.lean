/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePlaceList
public import SAP.CellsPositionLayer

@[expose] public section

/-! Lexicographic enumeration on the finer position grid. -/
namespace SAP.Runtime
open Cells

open Position
open Tiny (first)

@[instance_reducible] def positionOrder : LinearOrder Place :=
  let key : Place → Lex (Bool × Lex Position.grid.Cell) := fun p => toLex (p.1,toLex p.2)
  LinearOrder.lift' key (by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    obtain ⟨rfl,h'⟩ := Prod.mk.inj (toLex.injective h)
    exact Prod.ext rfl (toLex.injective h'))

def positionPlaces (a : ℕ) (g : ℤ) : List Place :=
  [false,true].product ((consecutive (256*first a g-40005) (256*(first a (g+1)-306))).product
    (List.finRange (Position.grid.n+1)))

def positionUsed (r : ℚ) (a : ℕ) (g : ℤ) :=
  (positionPlaces a g).filter fun p => decide (Position.grid.right p.2 ≤ r)

private theorem position_exact {α : Type} [LinearOrder α] (s : Finset α) (l : List α)
    (hp : l.Pairwise (· < ·)) (hm : ∀ i, i ∈ s ↔ i ∈ l) : s.sort = l :=
  s.sortedLT_sort.eq_of_mem_iff (List.sortedLT_iff_pairwise.mpr hp)
    (fun i => (Finset.mem_sort _).trans (hm i))

theorem positionIndexList (r : ℚ) (a : ℕ) (g : ℤ) :
    (List.finRange (palette r a g).card).map (fun c => (Layer.index r a g c).val) =
      positionUsed r a g := by
  let _ : LinearOrder Place := positionOrder
  change (List.finRange _).map ((palette r a g).orderEmbOfFin rfl) = _
  rw [Finset.listMap_orderEmbOfFin_finRange]
  refine @position_exact Place positionOrder _ _ ?_ ?_
  · apply List.Pairwise.filter
    have hb : [false,true].Pairwise (· < ·) := by simp
    have h := pairwiseProduct hb (pairwiseProduct
      (consecutive_sorted (256*first a g-40005) (256*(first a (g+1)-306))).pairwise
      (List.sortedLT_finRange (Position.grid.n+1)).pairwise)
    apply h.imp
    intro i j h
    change Prod.Lex (· < ·) (· < ·) (i.1,toLex i.2) (j.1,toLex j.2)
    exact Prod.lex_iff.mpr (Prod.lex_iff.mp h)
  · rintro ⟨b,k,j⟩
    have hh := Finset.ext_iff.mp (consecutive_set (256*first a g-40005) (256*(first a (g+1)-306))) k
    simp only [List.mem_toFinset] at hh
    cases b <;> simp [positionUsed,positionPlaces,member,levels,hh]


end SAP.Runtime
