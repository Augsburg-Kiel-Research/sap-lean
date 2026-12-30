/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.ContactRows

@[expose] public section

/-! On a simultaneous column there is no intervening live row between
the ends of a contact edge. The two labels therefore share a grid edge. -/
namespace SAP.Contact.Grid
open Finset Lax610153.CellGrid Lax610153.TriangleGrid
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {X : Instance α}
    {s : Finset α} {y : α → ℝ} {τ : ℚ}

theorem layered (hy : X.Fits s y) (ht : 0 < τ) (hu : τ ≤ 1)
    (tight : ∀ i ∈ s, (τ:ℝ)*(y i+X.height i) ≤ X.height i) :
    Nonempty (Layering (fun i j => edge X s y τ j i) s) := by
  let A := rows hy
  obtain ⟨f,ok⟩ := A.tag_exists
  let e (i : α) : Option ↥s := if h : i ∈ s then some ⟨i,h⟩ else none
  have he (i) (hi : i ∈ s) : e i = some ⟨i,hi⟩ := by simp [e,hi]
  refine pull A.ha A.hb f (Rows.all ok) (Rows.fiber ok) e ?_ ?_
  · intro i hi j hj eq
    rw [he _ hi,he _ hj] at eq
    exact congrArg Subtype.val (Option.some.inj eq)
  intro j i h
  have hi := h.1
  have hj := h.2.1
  refine ⟨hj,hi,?_⟩
  rw [he i hi,he j hj]
  let x := max (first X i) (first X j)
  have il : first X i ≤ x ∧ x ≤ last X i :=
    ⟨le_max_left _ _,max_le ((before X i i).mpr (X.valid i)) ((before X j i).mpr h.2.2.1.2)⟩
  have jl : first X j ≤ x ∧ x ≤ last X j :=
    ⟨le_max_right _ _,max_le ((before X i j).mpr h.2.2.1.1) ((before X j j).mpr (X.valid j))⟩
  have lt : row s y i < row s y j := (row_lt s y hi).mpr (increases h)
  apply SimpleGraph.Adj.symm
  refine Rows.adjacent ok (x := x) il jl lt ?_
  rintro (_|k) hk lo high
  · change row s y i < 1 at lo
    unfold row at lo
    omega
  · exact consecutive h ht hu (tight k k.property)
      (separate hy hi k.property lo il hk) (separate hy k.property hj high hk jl)

theorem trim (hy : X.Fits s y) (ht : 0 < τ) (hu : τ ≤ 1)
    (tight : ∀ i ∈ s, (τ:ℝ)*(y i+X.height i) ≤ X.height i)
    {n : ℕ} (hn : 0 < n) : Trim X s y τ (1/n) (depth n) := by
  obtain ⟨A⟩ := layered hy ht hu tight
  exact A.trim hn

end SAP.Contact.Grid
