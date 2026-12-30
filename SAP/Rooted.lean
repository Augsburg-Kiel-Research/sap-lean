/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-! Each connected set of bags has a highest occurrence. If two sets
meet, the higher one contains the highest occurrence of the lower one. -/
namespace SAP.Contact
open SimpleGraph
variable {N : Type} {T : SimpleGraph N}

structure Rooted (T : SimpleGraph N) where
  d : N → ℕ
  p : N → N
  step : ∀ x y, T.Adj x y → (p x = y ∧ d y < d x) ∨ (p y = x ∧ d x < d y)

theorem rooting (tree : T.IsTree) : Nonempty (Rooted T) := by
  obtain ⟨r⟩ := tree.connected.nonempty
  choose W hw using fun x => tree.connected.exists_isPath x r
  let d := fun x => (W x).length
  let p := fun x => (W x).snd
  have up (x y) (e : T.Adj x y) (miss : x ∉ (W y).support) :
      p x = y ∧ d y < d x := by
    have eq : W x = Walk.cons e (W y) :=
      Subtype.mk.inj <| (tree.isAcyclic.subsingleton_path x r).elim
        ⟨W x,hw x⟩ ⟨_,(hw y).cons miss (h := e)⟩
    simp [p,d,eq]
  refine ⟨⟨d,p,?_⟩⟩
  intro x y e
  by_cases h : x ∈ (W y).support
  · exact Or.inr (up y x e.symm
      (tree.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
        (hw y).reverse (hw x).reverse e.symm (by simpa using h) ∘
          (by intro h'; simpa using h')))
  · exact Or.inl (up x y e h)

namespace Rooted
variable (B : Rooted T) (P : N → Prop) (a : N)

inductive Above : N → Prop
  | self : P a → Above a
  | child {x : N} : P x → B.d (B.p x) < B.d x → Above (B.p x) → Above x

variable {B P a} {x b : N}
theorem Above.mem (h : B.Above P a x) : P x := by cases h <;> assumption

theorem Above.le (h : B.Above P a x) : B.d a ≤ B.d x := by
  induction h with
  | self => exact le_rfl
  | child _ lt _ ih => exact ih.trans lt.le

theorem Above.contains {Q : N → Prop} (h : B.Above P a x) (g : B.Above Q b x)
    (le : B.d a ≤ B.d b) : P b := by
  induction g with
  | self => exact h.mem
  | @child x _ lt prev ih =>
    cases h with
    | self => exact (lt.not_ge (le.trans prev.le)).elim
    | child _ _ h' => exact ih h'

theorem above (B : Rooted T) (con : (T.induce {x | P x}).Preconnected)
    (ha : P a) (least : ∀ i, P i → B.d a ≤ B.d i) (hx : P x) : B.Above P a x := by
  have move (u v : N) (e : T.Adj u v) (hv : P v) (hu : B.Above P a u) :
      B.Above P a v := by
    rcases B.step u v e with ⟨eq,lt⟩|⟨eq,lt⟩
    · cases hu with
      | self => exact (lt.not_ge (least _ hv)).elim
      | child _ _ prev => rwa [eq] at prev
    · exact .child hv (by rwa [eq]) (by rwa [eq])
  have run {u v : {x // P x}} (w : (T.induce {x | P x}).Walk u v)
      (hv : B.Above P a v) : B.Above P a u := by
    induction w with
    | nil => exact hv
    | @cons u v _ e _ ih => exact move _ _ (induce_adj.mp e).symm u.property (ih hv)
  obtain ⟨w⟩ := con ⟨x,hx⟩ ⟨a,ha⟩
  exact run w (.self ha)

end Rooted
end SAP.Contact
