/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeLarge
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Canonical records for finite sets

Sets are stored as lists of distinct records in lexicographic order of
their encodings. Equality and lookup of nested sets consequently use the
ordinary algorithms on encoded words. No enumeration of the power set
is involved.
-/
namespace SAP.Runtime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α A : Type} [Code A]

def ordered (a : α ↪ A) (s : Finset α) : List α :=
  letI := LinearOrder.lift' (fun i => code (a i)) (code.injective.comp a.injective)
  s.sort

@[simp] theorem mem_ordered (a : α ↪ A) (s : Finset α) (i : α) :
    i ∈ ordered a s ↔ i ∈ s := Finset.mem_sort _

theorem ordered_nodup (a : α ↪ A) (s : Finset α) : (ordered a s).Nodup :=
  Finset.sort_nodup _ _

@[simp] theorem ordered_set [DecidableEq α] (a : α ↪ A) (s : Finset α) :
    (ordered a s).toFinset = s := by ext; simp

@[simp] theorem ordered_length (a : α ↪ A) (s : Finset α) :
    (ordered a s).length = s.card := Finset.length_sort _

def pack (a : α ↪ A) : Finset α ↪ List A where
  toFun s := (ordered a s).map a
  inj' := by
    intro s t ht
    ext i
    have := congrArg (fun l => a i ∈ l) ht
    simpa using this

@[simp] theorem packed_mem (a : α ↪ A) (s : Finset α) (i : α) :
    a i ∈ pack a s ↔ i ∈ s := by
  change a i ∈ (ordered a s).map a ↔ _
  simp

@[simp] theorem packed_length (a : α ↪ A) (s : Finset α) :
    (pack a s).length = s.card := by
  change ((ordered a s).map a).length = _
  simp

@[simp] theorem packed_empty (a : α ↪ A) :
    pack a ∅ = [] := List.eq_nil_of_length_eq_zero (by simp)

variable [DecidableEq A]

private def clean (l : List A) :=
  l.dedup.mergeSort fun i j => decide (code i ≤ code j)

private theorem clean_time : ComputableInPolyTime (clean (A := A)) code code := by
  have cmp : ComputableInPolyTime (fun z : A × A => decide (code z.1 ≤ code z.2))
      (encProd code code) encBool := by
    have he : ComputableInPolyTime (fun i : A => code i) code encBits :=
      .of_eq fun _ => rfl
    exact bits_lex_le.comp ((he.comp (fst _ _)).prod (he.comp (snd _ _)))
  exact mergeSortWithInput (r := fun _ i j => code i ≤ code j)
    (dedup (id' (encIn := encList code)))
    (cmp.comp ((fst _ _).snd'.prod (snd _ _)))
    (fun _ _ _ _ => le_trans) (fun _ _ _ => le_total _ _)

private theorem clean_eq [DecidableEq α] (a : α ↪ A) (xs : List α) :
    clean (xs.map a) = pack a xs.toFinset := by
  let le := fun i j : α => decide (code (a i) ≤ code (a j))
  have hs : ordered a xs.toFinset = xs.dedup.mergeSort le := by
    let _ := LinearOrder.lift' (fun i => code (a i)) (code.injective.comp a.injective)
    have hd := (List.mergeSort_perm xs.dedup le).nodup_iff.mpr (List.nodup_dedup xs)
    have hp : (xs.dedup.mergeSort le).Pairwise (· ≤ ·) := by
      have ht (i j k : α) : le i j → le j k → le i k :=
        fun h h' => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true h'))
      have hu (i j : α) : (le i j || le j i) = true := by
        simp only [le,Bool.or_eq_true,decide_eq_true_eq]
        exact le_total _ _
      exact (List.pairwise_mergeSort ht hu _).imp fun h => of_decide_eq_true h
    have he := (List.toFinset_sort (· ≤ ·) hd).mpr hp
    have hset : (xs.dedup.mergeSort le).toFinset = xs.toFinset := by ext; simp
    rw [hset] at he
    exact he
  change clean (xs.map a) = (ordered a xs.toFinset).map a
  rw [hs,clean,List.dedup_map_of_injective a.injective]
  symm
  apply List.map_mergeSort
  intros
  rfl

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {I : Ω → Type}

abbrev HasSet (e : Ω → R) (a : ∀ x, I x ↪ A) (s : ∀ x, Finset (I x)) :=
  Runs e (fun x => pack (a x) (s x))

variable {a : ∀ x, I x ↪ A} {l : ∀ x, List (I x)} {s t : ∀ x, Finset (I x)}

theorem Scan.toSet [∀ x, DecidableEq (I x)] (h : Scan e l (fun x => a x)) :
    HasSet e a (fun x => (l x).toFinset) :=
  (Runs.call h clean_time).congr fun _ => clean_eq _ _

omit [DecidableEq A] in
theorem HasSet.scan (h : HasSet e a s) :
    Scan e (fun x => ordered (a x) (s x)) (fun x => a x) := h

omit [DecidableEq A] in
theorem HasSet.empty : HasSet e a (fun _ => ∅) :=
  (Runs.const []).congr fun _ => (packed_empty _).symm

omit [DecidableEq A] in
theorem HasSet.card (h : HasSet e a s) : Runs e (fun x => (s x).card) :=
  h.count.congr fun _ => packed_length _ _

theorem HasSet.eq [∀ x, DecidableEq (I x)] (h : HasSet e a s) (k : HasSet e a t) :
    Runs e (fun x => decide (s x = t x)) :=
  (h.equal k).congr fun _ => by simp

theorem HasSet.mem [∀ x, DecidableEq (I x)] (h : HasSet e a s) {i : ∀ x, I x}
    (k : Runs e (fun x => a x (i x))) :
    Runs e (fun x => decide (i x ∈ s x)) :=
  (h.member k).congr fun _ => by simp

end SAP.Runtime
