/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRouteRows
public import SAP.Mixed
public import Mathlib.Data.List.Lex

@[expose] public section

/-!
# Joint output of the two-row path and the profile dissection

The chosen route fixes all explicit addresses. The dissection assigns
other labels at the announced depths. The local width tests guarantee
the separation of these two parts of the solution.
-/
namespace SAP.Quantitative.Path.Sweep
open Finset Cells
variable {ι : Type} [LinearOrder ι] {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {ok : ι → Bool} {items : Finset (Item ι)} {levels : Finset ℚ}
    {p : Finset (Edge ι)} {s : Finset ι} {d : ι → ℚ}

def union (X : Instance ι) (p : Finset (Edge ι)) (s : Finset ι) (d : ι → ℚ) :=
  combine (explicit p) s (fun i => X.capacity - d i)

theorem union_spec (hp : (board T ok items levels).Route p)
    (h : (board T ok items levels).Witnessed p s d) :
    X.Valid (union X p s d) ∧ X.value (union X p s d).tasks = p.sum (reward T) + X.value s := by
  rw [← explicit_reward hp]
  apply combine_valid (lo := fun i => X.capacity - d i) (w := X.height)
    (explicit_valid hp) (h.valid hp)
  intro i hi
  refine ⟨i,⟨?_,?_⟩,le_rfl,le_rfl⟩
  · intro hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    have hh : ok (idOf x) = true := h.allowed _ hi
    exact Bool.false_ne_true ((live_limits hp hx).1.symm.trans hh)
  · intro j hj hm
    right
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    obtain ⟨t,ht,ia,ja⟩ := together T hm
    obtain ⟨e,he,rfl⟩ := layer hp ht
    have h₁ := (checked hp he).2.2.2.1 _ (persists hp hx he ja.1 ja.2)
    rw [atName_eq hp hx]
    exact h₁.2.2.2.2.trans (sub_le_sub_left (h.clear i hi e he ia) _)

variable [Fintype ι] (T ok items levels)

def search : Answer ι :=
  let B := board T ok items levels
  union X B.routeOf B.result.tasks (B.depth B.run)

variable {T ok items levels}

theorem search_valid (hp : (board T ok items levels).Route p) :
    X.Valid (search T ok items levels) := by
  obtain ⟨hr,hw,_⟩ := Path.Board.safe hp
  exact (union_spec hr hw).1

theorem search_bound (hp : (board T ok items levels).Route p)
    (h : (board T ok items levels).Witnessed p s d) :
    p.sum (reward T) + X.value s ≤ X.value (search T ok items levels).tasks := by
  obtain ⟨hr,hw,_,hh⟩ := Path.Board.solve hp h
  exact hh.trans_eq (union_spec hr hw).2.symm

end SAP.Quantitative.Path.Sweep
