/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeExterior

@[expose] public section

/-!
# Representing an exposed ceiling profile

For each label add a second zero-profit copy of the same lifetime. Its
height extends from zero to the top of the original explicit placement.
The copies are used to express a profile by ordinary row loads. Dropping
them from any output preserves the full profit and feasibility.
-/
namespace SAP.Quantitative.Rows.Copies
open Finset
variable {ι : Type}

abbrev Label (ι : Type) := ι ⊕ₗ ι

def original : ι ↪ Label ι := Function.Embedding.inl.trans toLex.toEmbedding
def copy : ι ↪ Label ι := Function.Embedding.inr.trans toLex.toEmbedding

def get (x : Label ι) := Sum.elim id id (ofLex x)

theorem cases (x : Label ι) : (∃ i, x = original i) ∨ ∃ i, x = copy i := by
  obtain ⟨x,rfl⟩ := toLex.surjective x
  cases x with
  | inl i => exact Or.inl ⟨i,rfl⟩
  | inr i => exact Or.inr ⟨i,rfl⟩

theorem disjoint (s t : Finset ι) : Disjoint (s.map original) (t.map copy) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  obtain ⟨k,_,he⟩ := mem_map.mp hj
  have hh : Sum.inr k = (Sum.inl j : ι ⊕ ι) := congrArg ofLex he
  contradiction

variable (X : Instance ι) (a : Answer ι)

def ceiling (i : ι) := max 0 (a.addr i) + X.height i

def extend : Instance (Label ι) where
  start x := X.start (get x)
  stop x := X.stop (get x)
  height x := Sum.elim X.height (ceiling X a) (ofLex x)
  valid x := X.valid _
  pos x := by
    rcases cases x with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact X.pos i
    · exact add_pos_of_nonneg_of_pos (le_max_left _ _) (X.pos i)
  capacity := X.capacity
  cap_pos := X.cap_pos
  profit x := Sum.elim X.profit (fun _ => 0) (ofLex x)
  profit_nonneg x := by
    rcases cases x with ⟨i,rfl⟩ | ⟨_,rfl⟩
    · exact X.profit_nonneg i
    · exact le_rfl

def lift (a : Answer ι) : Answer (Label ι) :=
  ⟨a.tasks.map original,fun x => a.addr (get x)⟩

def row (s : Finset ι) : Answer (Label ι) := ⟨s.map copy,fun _ => 0⟩

theorem orig_value (s : Finset ι) : (extend X a).value (s.map original) = X.value s := by
  rw [Instance.value,sum_map]
  rfl

variable {X a}

theorem ceiling_eq (ha : X.Valid a) {i : ι} (hi : i ∈ a.tasks) :
    ceiling X a i = a.addr i + X.height i := by
  rw [ceiling,max_eq_right (Rat.cast_nonneg.mp (ha.bottom i hi))]

theorem lift_valid (ha : X.Valid a) : (extend X a).Valid (lift a) := by
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact ha.bottom i hi
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact ha.top i hi
  · intro j hj k hk ne hm
    obtain ⟨j,hj',rfl⟩ := mem_map.mp hj
    obtain ⟨k,hk',rfl⟩ := mem_map.mp hk
    exact ha.sep j hj' k hk' (fun e => ne (by rw [e])) hm

variable [LinearOrder ι] [Fintype ι]

def project (b : Answer (Label ι)) : Answer ι :=
  ⟨univ.filter (fun i => original i ∈ b.tasks),fun i => b.addr (original i)⟩

theorem project_valid {b : Answer (Label ι)} (hb : (extend X a).Valid b) :
    X.Valid (project b) :=
  ⟨fun _ hi => hb.bottom _ (mem_filter.mp hi).2,fun _ hi => hb.top _ (mem_filter.mp hi).2,
    fun _ hi _ hj ne hm => hb.sep _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
      (fun he => ne (original.injective he)) hm⟩

theorem project_value (X : Instance ι) (a : Answer ι) (b : Answer (Label ι)) :
    X.value (project b).tasks = (extend X a).value b.tasks := by
  rw [← orig_value X a]
  apply sum_subset
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2
  · intro x hx hn
    rcases cases x with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact False.elim (hn (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩))
    · rfl

end SAP.Quantitative.Rows.Copies
