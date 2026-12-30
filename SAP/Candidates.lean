/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Dissection
public import SAP.Exact

@[expose] public section

/-! A cut may carry several proposed placements of the same original task.
Only one can be selected. Projecting a legal candidate set to labels
preserves the value and gives a rational fixed-address packing. -/
namespace SAP.Dissection

open Finset
variable {ι α : Type} [DecidableEq α] [DecidableEq ι] {X : Instance ι}

structure Candidates (X : Instance ι) (α : Type) where
  name : α → ι
  addr : α → ℚ
  nonneg : ∀ i, 0 ≤ addr i
  top : ∀ i, addr i + X.height (name i) ≤ X.capacity

namespace Candidates
variable (c : Candidates X α) {s : Finset α}

def weight (i : α) := X.profit (c.name i)
def ok (i j : α) := c.name i ≠ c.name j ∧ (X.Meet (c.name i) (c.name j) →
  c.addr i + X.height (c.name i) ≤ c.addr j ∨ c.addr j + X.height (c.name j) ≤ c.addr i)

instance : DecidableRel c.ok := by intro i j; unfold ok; infer_instance

omit [DecidableEq α] [DecidableEq ι] in
theorem symm (i j : α) (h : c.ok i j) : c.ok j i :=
  ⟨Ne.symm h.1,fun hm => (h.2 (X.meet_symm hm)).symm⟩

def answer (s : Finset α) : Answer ι :=
  ⟨s.image c.name,fun j => ∑ i ∈ s, if c.name i = j then c.addr i else 0⟩

omit [DecidableEq α] [DecidableEq ι] in
theorem injection (h : Legal c.ok s) : Set.InjOn c.name ↑s :=
  fun i hi j hj eq => by_contra fun ne => (h i hi j hj ne).1 eq

omit [DecidableEq α] in
theorem bottom (h : Legal c.ok s) {i : α} (hi : i ∈ s) :
    (c.answer s).addr (c.name i) = c.addr i := by
  simp only [answer]
  rw [sum_eq_single_of_mem i hi,ite_eq_left rfl]
  intro j hj ne
  exact ite_eq_right (h j hj i hi ne).1

omit [DecidableEq α] in
theorem profit (h : Legal c.ok s) : X.value (c.answer s).tasks = s.sum c.weight := by
  unfold Instance.value
  exact sum_image (c.injection h)

omit [DecidableEq α] in
theorem valid (h : Legal c.ok s) : X.Valid (c.answer s) := by
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [c.bottom h hi]
    exact Rat.cast_nonneg.mpr (c.nonneg i)
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [c.bottom h hi]
    exact_mod_cast c.top i
  · intro k hk l hl ne hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    have ne' : i ≠ j := fun e => ne (congrArg _ e)
    rw [c.bottom h hi,c.bottom h hj]
    exact_mod_cast (h i hi j hj ne').2 hm

def run (states : List (Region α)) (rules : Region α → List (Rule α)) (root : Region α) :=
  c.answer (solve c.weight states rules root.card root)

theorem run_spec {states : List (Region α)} {rules : Region α → List (Rule α)}
    {root : Region α} (sys : System c.ok states rules) (h : root ∈ states) :
    X.Valid (c.run states rules root) ∧ ∀ s, Derives rules root s →
      s.sum c.weight ≤ X.value (c.run states rules root).tasks := by
  have legal := (safe c.weight sys root.card h).2
  refine ⟨c.valid legal,fun t ht => ?_⟩
  rw [run,c.profit legal]
  exact complete _ sys h ht _ le_rfl

end Candidates
end SAP.Dissection
