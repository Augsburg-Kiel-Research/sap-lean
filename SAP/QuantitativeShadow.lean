/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSegmentSearch

@[expose] public section

/-!
# A fixed collection of all possible profile copies

For each label include one shadow with unchanged height and one
for each possible supporting label. All shadows have zero profit.
The copies are used to express a profile by ordinary row loads. Dropping
them from any output preserves the full profit and feasibility.
-/
namespace SAP.Quantitative.Rows.Shadow
attribute [local instance] Path.Board.choiceOrder
set_option synthInstance.maxSize 512
open Finset
variable {ι : Type}


abbrev Extra (ι : Type) := Path.Choice ι ι
abbrev Label (ι : Type) := ι ⊕ₗ Extra ι

def original : ι ↪ Label ι := Function.Embedding.inl.trans toLex.toEmbedding
def extra : Extra ι ↪ Label ι := Function.Embedding.inr.trans toLex.toEmbedding

def get (x : Label ι) := Sum.elim id (fun e => (ofLex e).1) (ofLex x)

theorem cases (x : Label ι) : (∃ i, x = original i) ∨ ∃ e, x = extra e := by
  obtain ⟨x,rfl⟩ := toLex.surjective x
  cases x with
  | inl i => exact Or.inl ⟨i,rfl⟩
  | inr i => exact Or.inr ⟨i,rfl⟩

def copy (f : ι → Option ι) : ι ↪ Label ι where
  toFun i := extra (toLex (i,f i))
  inj' _ _ h := congrArg get h

theorem disjoint (s t : Finset ι) (f : ι → Option ι) :
    Disjoint (s.map original) (t.map (copy f)) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  obtain ⟨k,_,he⟩ := mem_map.mp hj
  have hh : Sum.inr (toLex (k,f k)) = (Sum.inl j : ι ⊕ Extra ι) := congrArg ofLex he
  contradiction

variable (X : Instance ι)

def top (e : Extra ι) := (ofLex e).2.elim 0 X.height + X.height (ofLex e).1

def extend : Instance (Label ι) where
  start x := X.start (get x)
  stop x := X.stop (get x)
  height x := Sum.elim X.height (top X) (ofLex x)
  valid x := X.valid _
  pos x := by
    rcases cases x with ⟨i,rfl⟩ | ⟨e,rfl⟩
    · exact X.pos i
    · change 0 < top X e
      unfold top
      cases (ofLex e).2 with
      | none => exact add_pos_of_nonneg_of_pos le_rfl (X.pos _)
      | some j => exact add_pos (X.pos j) (X.pos _)
  capacity := X.capacity
  cap_pos := X.cap_pos
  profit x := Sum.elim X.profit (fun _ => 0) (ofLex x)
  profit_nonneg x := by
    rcases cases x with ⟨i,rfl⟩ | ⟨_,rfl⟩
    · exact X.profit_nonneg i
    · exact le_rfl

def lift (a : Answer ι) : Answer (Label ι) :=
  ⟨a.tasks.map original,fun x => a.addr (get x)⟩


def row (s : Finset ι) (f : ι → Option ι) : Answer (Label ι) := ⟨s.map (copy f),fun _ => 0⟩

theorem orig_value (s : Finset ι) : (extend X).value (s.map original) = X.value s := by
  rw [Instance.value,sum_map]
  rfl

variable {X} {a : Answer ι}

theorem lift_valid (ha : X.Valid a) : (extend X).Valid (lift a) := by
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

theorem project_valid {b : Answer (Label ι)} (hb : (extend X).Valid b) :
    X.Valid (project b) :=
  ⟨fun _ hi => hb.bottom _ (mem_filter.mp hi).2,fun _ hi => hb.top _ (mem_filter.mp hi).2,
    fun _ hi _ hj ne hm => hb.sep _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
      (fun he => ne (original.injective he)) hm⟩

theorem project_value (X : Instance ι) (b : Answer (Label ι)) :
    X.value (project b).tasks = (extend X).value b.tasks := by
  rw [← orig_value X]
  apply sum_subset
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2
  · intro x hx hn
    rcases cases x with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact False.elim (hn (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩))
    · rfl

end SAP.Quantitative.Rows.Shadow
