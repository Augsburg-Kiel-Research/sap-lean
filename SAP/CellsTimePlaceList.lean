/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTiny
public import SAP.CostInterval

@[expose] public section

/-! Lexicographic indexing of a filtered palette is realized by a sorted enumeration and one filter. -/
namespace SAP.Runtime
open Cells


open Tiny

theorem pairwiseProduct {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {l : List α} {v : List β} (hl : l.Pairwise r) (hv : v.Pairwise s) :
    (l.product v).Pairwise (Prod.Lex r s) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons i l ih =>
    rw [List.pairwise_cons] at hl
    have eq : (i::l).product v = v.map (Prod.mk i) ++ l.product v := rfl
    rw [eq,List.pairwise_append,List.pairwise_map]
    refine ⟨hv.imp (fun h => Prod.Lex.right _ h),ih hl.2,?_⟩
    intro x hx y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact Prod.Lex.left _ _ (hl.1 y.1 (List.mem_product.mp hy).1)

@[instance_reducible] def placeOrder : LinearOrder Place :=
  let key : Place → Lex (Bool × Lex trial.Cell) := fun p => toLex (p.1,toLex p.2)
  LinearOrder.lift' key (by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    obtain ⟨rfl,h'⟩ := Prod.mk.inj (toLex.injective h)
    exact Prod.ext rfl (toLex.injective h'))

def allPlaces (a : ℕ) (g : ℤ) : List Place :=
  [false,true].product ((consecutive (first a g-305) (first a (g+1)-306)).product
    (List.finRange (trial.n+1)))

def usedPlaces (r : ℚ) (a : ℕ) (g : ℤ) :=
  (allPlaces a g).filter fun p => decide (trial.right p.2 ≤ r)

private theorem sorted_exact {α : Type} [LinearOrder α] (s : Finset α) (l : List α)
    (hp : l.Pairwise (· < ·)) (hm : ∀ i, i ∈ s ↔ i ∈ l) : s.sort = l :=
  s.sortedLT_sort.eq_of_mem_iff (List.sortedLT_iff_pairwise.mpr hp)
    (fun i => (Finset.mem_sort _).trans (hm i))

theorem indexList (r : ℚ) (a : ℕ) (g : ℤ) :
    (List.finRange (palette r a g).card).map (fun c => (Layer.index r a g c).val) =
      usedPlaces r a g := by
  let _ : LinearOrder Place := placeOrder
  change (List.finRange _).map ((palette r a g).orderEmbOfFin rfl) = _
  rw [Finset.listMap_orderEmbOfFin_finRange]
  refine @sorted_exact Place placeOrder _ _ ?_ ?_
  · apply List.Pairwise.filter
    have hb : [false,true].Pairwise (· < ·) := by simp
    have h := pairwiseProduct hb (pairwiseProduct
      (consecutive_sorted (first a g-305) (first a (g+1)-306)).pairwise
      (List.sortedLT_finRange (trial.n+1)).pairwise)
    apply h.imp
    intro i j h
    change Prod.Lex (· < ·) (· < ·) (i.1,toLex i.2) (j.1,toLex j.2)
    exact Prod.lex_iff.mpr (Prod.lex_iff.mp h)
  · rintro ⟨b,k,j⟩
    have hh := Finset.ext_iff.mp (consecutive_set (first a g-305) (first a (g+1)-306)) k
    simp only [List.mem_toFinset] at hh
    cases b <;> simp [usedPlaces,allPlaces,member,levels,hh]

end SAP.Runtime
