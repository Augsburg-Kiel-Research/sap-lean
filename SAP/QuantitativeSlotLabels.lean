/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRouteEncode
public import SAP.CellsMarksOutput
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Single-slot labels for the disjoint-mark solver

Compress the real labels to their scheduled slots and add one
zero-profit auxiliary label at each slot. A width announcement can
now be used as a single-slot mark. The original meet relation and
the real-label profits are preserved exactly.
-/
namespace SAP.Quantitative.Path.Slots
open Finset Cells
variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)

abbrev Label (ι : Type) (m : ℕ) := ι ⊕ₗ Fin m

def orig : ι ↪ Label ι m := Function.Embedding.inl.trans toLex.toEmbedding
def point : Fin m ↪ Label ι m := Function.Embedding.inr.trans toLex.toEmbedding

def first (i : Label ι m) := Sum.elim T.first Fin.val (ofLex i)
def last (i : Label ι m) := Sum.elim T.last Fin.val (ofLex i)

theorem cases (i : Label ι m) : (∃ j, i = orig j) ∨ ∃ t, i = point t := by
  obtain ⟨x,rfl⟩ := toLex.surjective i
  cases x with
  | inl i => exact Or.inl ⟨i,rfl⟩
  | inr t => exact Or.inr ⟨t,rfl⟩

theorem length (i : Label ι m) : first T i ≤ last T i := by
  rcases cases i with ⟨j,rfl⟩ | ⟨t,rfl⟩
  · exact T.length j
  · exact le_rfl

theorem ends (i : Label ι m) : last T i < m := by
  rcases cases i with ⟨j,rfl⟩ | ⟨t,rfl⟩
  · exact T.ends j
  · exact t.isLt

def data : Instance (Label ι m) where
  start i := first T i
  stop i := (last T i + 1 : ℕ)
  valid i := Nat.cast_lt.mpr (Nat.lt_succ_iff.mpr (length T i))
  height i := Sum.elim X.height (fun _ => 1) (ofLex i)
  pos i := by
    rcases cases i with ⟨j,rfl⟩ | ⟨_,rfl⟩
    · exact X.pos j
    · exact zero_lt_one
  capacity := X.capacity
  cap_pos := X.cap_pos
  profit i := Sum.elim X.profit (fun _ => 0) (ofLex i)
  profit_nonneg i := by
    rcases cases i with ⟨j,rfl⟩ | ⟨_,rfl⟩
    · exact X.profit_nonneg j
    · exact le_rfl

def ids := T.ids.map orig ++ (List.finRange m).map point

theorem nodup : (ids T).Nodup := by
  refine List.nodup_append.mpr ⟨T.nodup.map orig.injective,
    (List.nodup_finRange _).map point.injective,?_⟩
  intro i hi k hk heq
  subst k
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨t,_,e⟩ := List.mem_map.mp hk
  have he : Sum.inr t = (Sum.inl j : ι ⊕ Fin m) := congrArg ofLex e
  contradiction

theorem all (i : Label ι m) : i ∈ ids T := by
  rcases cases i with ⟨j,rfl⟩ | ⟨t,rfl⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,T.all _,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩)

def clock : Schedule (data T) m where
  first := first T
  last := last T
  length := length T
  ends := ends T
  starts i j := by
    change _ ↔ ((first T i:ℚ) ≤ first T j ∧ (first T j:ℚ) < ((last T i+1:ℕ):ℚ))
    rw [Nat.cast_le,Nat.cast_lt,Nat.lt_succ_iff]
  ids := (ids T).mergeSort fun i j => decide (first T j ≤ first T i)
  nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (nodup T)
  all i := List.mem_mergeSort.mpr (all T i)
  sorted := by
    let le := fun i j => decide (first T j ≤ first T i)
    have ht : ∀ i j k, le i j → le j k → le i k :=
      fun _ _ _ a b => decide_eq_true ((of_decide_eq_true b).trans (of_decide_eq_true a))
    have hc : ∀ i j, (le i j || le j i) = true := by
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    exact (List.pairwise_mergeSort ht hc (ids T)).imp fun e => of_decide_eq_true e

theorem meet (i j : ι) : (data T).Meet (orig i) (orig j) ↔ X.Meet i j :=
  (Path.Board.meet_iff (clock T) _ _).symm.trans (Path.Board.meet_iff T _ _)

theorem value (s : Finset ι) : (data T).value (s.map orig) = X.value s := by
  rw [Instance.value,sum_map]; rfl

theorem project {s : Finset ι} {y : Label ι m → ℝ} (h : (data T).Fits (s.map orig) y) :
    X.Fits s (fun i => y (orig i)) :=
  ⟨fun i hi => h.bottom _ (mem_map.mpr ⟨i,hi,rfl⟩),
   fun i hi => h.top _ (mem_map.mpr ⟨i,hi,rfl⟩),
   fun i hi j hj ne hm => h.sep _ (mem_map.mpr ⟨i,hi,rfl⟩) _ (mem_map.mpr ⟨j,hj,rfl⟩)
     (fun eq => ne (orig.injective eq)) ((meet T i j).mpr hm)⟩

end SAP.Quantitative.Path.Slots
