/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeConstant
public import SAP.CellsTimeMaybe

@[expose] public section

/-! Finite sets sorted by any polynomial comparison, using the rank of each member. -/
namespace SAP.Runtime
open Finset

variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {I : Ω → Type} [∀ x, LinearOrder (I x)] {e : Ω → R} {a : ∀ x, I x ↪ A}
    {s : ∀ x, Finset (I x)}

structure Sorts (e : Ω → R) {I : Ω → Type} [∀ x, LinearOrder (I x)] (a : ∀ x, I x ↪ A) : Prop where
  le : ∀ {Γ : Type 1} {B : Type} [Code B] (p : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (p y)) → ∀ {i j : ∀ y, I (p y)},
      Runs z (fun y => a (p y) (i y)) → Runs z (fun y => a (p y) (j y)) →
      Runs z (fun y => decide (i y ≤ j y))

theorem Sorts.pull (h : Sorts e a) (p : Γ → Ω) {z : Γ → B}
    (hz : Runs z (fun y => e (p y))) : Sorts z (fun y => a (p y)) := by
  constructor
  intro Γ' _ _ q r hr i j hi hj
  exact h.le (p ∘ q) (hz.base (p := q) hr) hi hj

private def countBelow {α : Type} [LinearOrder α] (s : Finset α) (i : α) : ℚ :=
  (s.filter (· ≤ i)).card

private theorem count_sorted {α : Type} [LinearOrder α] (a : α ↪ A) (s : Finset α) :
    (ordered a s).mergeSort (fun i j => decide (countBelow s i ≤ countBelow s j)) =
      s.sort (· ≤ ·) := by
  let r := fun i j => decide (countBelow s i ≤ countBelow s j)
  let l := (ordered a s).mergeSort r
  have hn := (List.mergeSort_perm (ordered a s) r).nodup_iff.mpr (ordered_nodup a s)
  have ht (i j k : α) : r i j → r j k → r i k := fun h g =>
    decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true g))
  have hu (i j : α) : (r i j || r j i) = true := by
    simp only [r,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have hs : l.toFinset = s := by ext; simp [l]
  have hp : l.Pairwise (· ≤ ·) := by
    apply (List.pairwise_mergeSort ht hu _).imp_of_mem
    intro i j hi _ h
    have hm : i ∈ s := by rw [← hs];exact List.mem_toFinset.mpr hi
    by_contra! hji
    have hlt : s.filter (· ≤ j) ⊂ s.filter (· ≤ i) := by
      refine ⟨fun _ hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,(mem_filter.mp hk).2.trans hji.le⟩,?_⟩
      intro hk
      exact hji.not_ge (mem_filter.mp (hk (mem_filter.mpr ⟨hm,le_rfl⟩))).2
    exact (not_le_of_gt (show countBelow s j < countBelow s i by
      unfold countBelow; exact_mod_cast card_lt_card hlt)) (of_decide_eq_true h)
  have he := (List.toFinset_sort (· ≤ ·) hn).mpr hp
  rw [hs] at he
  exact he.symm

theorem Sorts.sorted [DecidableEq A] (h : Sorts e a) (hs : HasSet e a s) :
    Scan e (fun x => (s x).sort (· ≤ ·)) (fun x => a x) := by
  let c := setRead s e a
  have hi : Runs c (fun u => a u.w u.item) := HasSet.item
  have ht : HasSet c (fun u => a u.w) (fun u => s u.w) := hs.capture
  let p := fun u : Cursor (fun u : Cursor (fun x => ordered (a x) (s x)) =>
    ordered (a u.w) (s u.w)) => u.w.w
  have hh := HasSet.filter ht (fun u j => j ≤ u.item)
    (h.le p (Runs.input e).capture.capture HasSet.item hi.capture)
  apply (hs.scan.sort (fun x => countBelow (s x)) (HasSet.card hh).cast).congr
  intro x
  dsimp only
  rw [count_sorted]

end SAP.Runtime
