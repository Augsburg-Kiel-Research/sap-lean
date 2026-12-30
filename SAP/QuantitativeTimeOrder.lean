/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeArgmax

@[expose] public section

/-! Using the input order for labels and the usual order for rational coordinates. -/
namespace SAP.Runtime
open Finset

namespace Low

scoped instance sortOrder (D : Source) : LinearOrder D.Label where
  __ := (LinearOrder.lift' D.index D.index.injective).toPartialOrder
  le_total := (LinearOrder.lift' D.index D.index.injective).le_total
  toDecidableLE := (LinearOrder.lift' D.index D.index.injective).toDecidableLE
  toDecidableEq := D.dec

private theorem sort_key {α A : Type} [LinearOrder α] [Code A] (a : α ↪ A) (s : Finset α)
    (k : α → ℚ) (hk : ∀ i j, k i ≤ k j ↔ i ≤ j) :
    (ordered a s).mergeSort (fun i j => decide (k i ≤ k j)) = s.sort (· ≤ ·) := by
  let r := fun i j => decide (k i ≤ k j)
  let l := (ordered a s).mergeSort r
  have hn := (List.mergeSort_perm (ordered a s) r).nodup_iff.mpr (ordered_nodup a s)
  have ht (i j t : α) : r i j → r j t → r i t := fun h g =>
    decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true g))
  have hu (i j : α) : (r i j || r j i) = true := by
    simp only [r,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have hp : l.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort ht hu _).imp fun h => (hk _ _).mp (of_decide_eq_true h)
  have he := (List.toFinset_sort (· ≤ ·) hn).mpr hp
  have hs : l.toFinset = s := by ext; simp [l]
  rw [hs] at he
  exact he.symm

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
abbrev Jobs (e : Ω → R) (D : Ω → Source) (s : ∀ x, Finset (D x).Label) :=
  HasSet e (fun x => (D x).key) s

abbrev Rationals (e : Ω → R) (s : Ω → Finset ℚ) :=
  HasSet e (fun _ => Function.Embedding.refl ℚ) s

variable {s : ∀ x, Finset (D x).Label}

theorem Jobs.sorted (h : Jobs e D s) : HasJobs e D (fun x => (s x).sort (· ≤ ·)) := by
  let b := fun x => (D x).key
  have hk : HasJob (setRead s e b) (fun u => D u.w) (fun u => u.item) := HasSet.item
  apply (h.scan.sort (fun x i => ((D x).index i:ℚ)) hk.index.cast).congr
  intro x
  dsimp only
  rw [sort_key (D x).key (s x) (fun i => ((D x).index i:ℚ)) (hk := fun i j => by
    change ((D x).index i:ℚ) ≤ (D x).index j ↔ (D x).index i ≤ (D x).index j
    simp)]
  rfl

theorem Rationals.sorted {v : Ω → Finset ℚ} (h : Rationals e v) :
    Runs e (fun x => (v x).sort (· ≤ ·)) := by
  apply (h.scan.sort (fun _ i => i) HasSet.item).congr
  intro x
  dsimp only
  rw [sort_key (Function.Embedding.refl ℚ) (v x) (fun i => i) (hk := fun _ _ => Iff.rfl)]
  exact List.map_id _

theorem allJobs (h : HasInput e D) : Jobs e D (fun _ => univ) := by
  apply (Scan.toSet (a := fun x => (D x).key) h.ids).congr
  intro x
  dsimp only
  rw [show (D x).ids.toFinset = univ by ext; simp [Source.all]]

theorem tasks {t : ∀ x, Answer (D x).Label} (h : HasAnswer e D t) (hd : HasInput e D) :
    Jobs e D (fun x => (t x).tasks) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  let d := fun u : Cursor (fun x => (D x).ids) => D u.w
  have hi : HasJob c d (fun u => u.item) := HasJobs.item
  have ht : HasAnswer c d (fun u => t u.w) := h.capture
  apply (Scan.toSet (a := fun x => (D x).key) (Scan.filter hd.ids
    (fun x i => decide (i ∈ (t x).tasks)) (ht.mark hi))).congr
  intro x
  apply congrArg (pack (D x).key)
  ext
  simp [Source.all]

end Low

end SAP.Runtime
