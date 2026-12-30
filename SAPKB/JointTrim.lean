/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.ContactRows
public import SAP.JointContact

@[expose] public section

/-! On a simultaneous column there is no intervening live row between
the ends of a contact edge. The two labels therefore share a grid edge. -/
namespace SAP.Contact.Grid
open Finset Lax610153.CellGrid Lax610153.TriangleGrid
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {X : Instance α}
    {s : Finset α} {y : α → ℝ} {H : List ℚ}

theorem anchor_layers (hy : X.Fits s y) (ha : Joint.Anchored X s y H) :
    Nonempty (Layering (fun i j => Joint.link X s y H j i) s) := by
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
  have lt : row s y i < row s y j := (row_lt s y hi).mpr (Joint.higher h)
  apply SimpleGraph.Adj.symm
  refine Rows.adjacent ok (x := x) il jl lt ?_
  rintro (_|k) hk lo high
  · change row s y i < 1 at lo
    unfold row at lo
    omega
  · obtain ⟨b,hb,hl,hr⟩ := ha _ k.property
    exact h.2.2.2.1 ⟨b,hb,(separate hy hi k.property lo il hk).trans hl,
      hr.trans (separate hy k.property hj high hk jl)⟩

theorem anchor_trim (hy : X.Fits s y) (ha : Joint.Anchored X s y H)
    {n : ℕ} (hn : 0 < n) : Joint.Trim X s y H (1/n) (depth n) := by
  obtain ⟨A⟩ := anchor_layers hy ha
  exact Joint.trim hn A

end SAP.Contact.Grid
