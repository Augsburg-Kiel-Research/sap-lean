/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeIteration
public import SAP.RuntimeThird

@[expose] public section

/-! Selecting the first maximum in a list of encoded records, including ties. -/
namespace SAP.Runtime
open Finset

private theorem firstMax {α A : Type} (a : α → A) (f : α → ℚ) (xs : List α) :
    ((xs.filter fun i => decide (∀ j ∈ xs, f j ≤ f i)).map a)[0]? = (xs.argmax f).map a := by
  induction xs with
  | nil => simp
  | cons i l ih =>
    rw [List.argmax_cons]
    cases he : l.argmax f with
    | none =>
      rw [List.argmax_eq_none.mp he]
      simp
    | some j =>
      have hj : j ∈ l.argmax f := he
      have hh := List.argmax_mem hj
      dsimp only
      by_cases h : f i < f j
      · have hn : ¬(∀ k ∈ i::l, f k ≤ f i) := fun h' => h.not_ge (h' _ (List.mem_cons_of_mem _ hh))
        rw [List.filter_cons,ite_eq_right (by simpa using hn),ite_eq_left h]
        have hl : (l.filter fun t => decide (∀ k ∈ i::l, f k ≤ f t)) =
            (l.filter fun t => decide (∀ k ∈ l, f k ≤ f t)) := by
          apply List.filter_congr
          intro t _
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq,List.forall_mem_cons]
          exact ⟨And.right,fun hh' => ⟨h.le.trans (hh' _ hh),hh'⟩⟩
        rw [hl,ih,he]
      have h' : ∀ k ∈ i::l, f k ≤ f i := by
        rw [List.forall_mem_cons]
        exact ⟨le_rfl,fun _ hk => (List.le_of_mem_argmax hk hj).trans (le_of_not_gt h)⟩
      rw [List.filter_cons,ite_eq_left (decide_eq_true h'),ite_eq_right h]
      rfl

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {I : Ω → Type} {e : Ω → R} {l : ∀ x, List (I x)} {a : ∀ x, I x → A}

theorem Scan.maxRecord (h : Scan e l a) (f : ∀ x, I x → ℚ)
    (k : Runs (read l e a) (fun u => f u.w u.item)) :
    Runs e (fun x => ((l x).argmax (f x)).map (a x)) := by
  let xs := fun x => (l x).map fun i => (a x i,f x i)
  have hx : Runs e xs := h.map _ ((Runs.item _ _ _).pair k)
  let c := read xs e (fun _ i => i)
  have hi : Runs c (fun u => u.item.2) := (Runs.item _ _ _).snd
  have hs : Runs c (fun u => xs u.w) := hx.capture
  let p := fun x (i : A × ℚ) => decide (∀ j ∈ xs x, j.2 ≤ i.2)
  have hp : Runs c (fun u => p u.w u.item) := by
    refine Scan.forallMem hs.records (fun u j => j.2 ≤ u.item.2) ?_
    exact (Runs.item _ _ _).snd.le hi.capture
  have hm := (hx.records.filter p hp).map (fun _ i => i.1) (Runs.item _ _ _).fst
  apply (Runs.atIndex hm (.const 0)).congr
  intro x
  rw [← firstMax (a x) (f x)]
  simp [xs,p,List.filter_map,Function.comp_def]

end SAP.Runtime
