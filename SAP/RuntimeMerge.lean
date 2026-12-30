/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeMenu

@[expose] public section

/-! # Retaining the last witness for each frontier key -/
namespace SAP.Runtime
open DSA.Sweep Turing.MultiTapeTM

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B] [DecidableEq B]
    {I : Ω → Type} {e : Ω → R} {l : ∀ x, List (I x)} {a : ∀ x, I x → A}

theorem Runs.mergePairs {v : Ω → List (A × B)} (h : Runs e v) :
    Runs e (fun x => merge Prod.snd (v x)) := by
  let s (_ : Ω) (u : List (A × B)) := merge Prod.snd u.reverse
  have step : Runs (stepInput (fun x => (v x).reverse) e (fun _ i => i) s)
      (fun t => s t.w (t.seen ++ [t.item])) := by
    let ctx := stepInput (fun x => (v x).reverse) e (fun _ i => i) s
    have old := (Runs.input ctx).fst.snd
    have cur := (Runs.input ctx).snd
    have keys := old.select (fun _ => Prod.snd) Runs.slot.snd
    apply ((keys.member cur.snd).branch old (cur.cons old)).congr
    intro t
    simp only [ctx,stepInput,s,List.reverse_append,List.reverse_singleton,
      List.singleton_append,merge]
  have size := h.count.bound.mul (((PolyBounded.const 2).mul h.size).add (.const 1))
  have cost (x : Ω) (u : List (A × B)) (hu : u <+: (v x).reverse) :
      bits (s x u) ≤ (v x).length * (2*bits (v x)+1) := by
    apply bits_subset
    · exact (merge_sublist _ _).length_le.trans
        (by simpa only [List.length_reverse] using
          (List.length_reverse (as := u)).le.trans hu.length_le)
    · intro z hz
      exact List.mem_reverse.mp (hu.subset (List.mem_reverse.mp
        ((merge_sublist Prod.snd u.reverse).subset hz)))
  exact (Scan.fold h.reverse.records s (.const []) step size cost).congr
    fun _ => by simp [s]

omit [Code A] [Code B] in
private theorem merge_pairs {ι : Type} (l : List ι) (f : ι → A) (key : ι → B) :
    merge Prod.snd (l.map (fun i => (f i,key i))) =
      (merge key l).map (fun i => (f i,key i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,merge,ih,List.map_map,Function.comp_def]
    split <;> rfl

theorem Scan.merge (h : Scan e l a) (key : ∀ x, I x → B)
    (k : Runs (read l e a) (fun u => key u.w u.item)) :
    Scan e (fun x => DSA.Sweep.merge (key x) (l x)) a := by
  have hk := h.map (fun x i => (a x i,key x i)) ((Runs.item _ _ _).pair k)
  apply (hk.mergePairs.select (fun _ => Prod.fst) Runs.slot.fst).congr
  intro x
  rw [merge_pairs,List.map_map]
  rfl

end SAP.Runtime
