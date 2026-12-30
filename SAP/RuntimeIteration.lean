/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeMenu
public import SAP.CellsStates

@[expose] public section

/-! # Iteration with an explicit size bound for every live state -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {n : Ω → ℕ} {a : Ω → ℕ → A}

structure Lap (n : Ω → ℕ) where
  w : Ω
  i : ℕ
  lt : i < n w

def iterInput (e : Ω → R) (n : Ω → ℕ) (a : Ω → ℕ → A) (u : Lap n) :=
  ((e u.w,a u.w u.i),u.i)

theorem Runs.prev : Runs (iterInput e n a) (fun u => a u.w u.i) := (Runs.input _).fst.snd
theorem Runs.num : Runs (iterInput e n a) (fun u => u.i) := (Runs.input _).snd
theorem Runs.outer {f : Ω → B} (h : Runs e f) :
    Runs (iterInput e n a) (fun u => f u.w) :=
  h.base (p := Lap.w) (Runs.input _).fst.fst

theorem Runs.iter (h : Runs e n) (a : Ω → ℕ → A)
    (init : Runs e (fun x => a x 0))
    (next : Runs (iterInput e n a) (fun u => a u.w (u.i+1)))
    {b : Ω → ℕ} (size : Bound e b)
    (cost : ∀ x i, i ≤ n x → bits (a x i) ≤ b x) :
    Runs e (fun x => a x (n x)) := by
  let l := fun x => List.range (n x)
  let s := fun x (xs : List ℕ) => a x xs.length
  let c := stepInput l e (fun _ i => i) s
  have item (t : Tick l) : t.item = t.seen.length := by
    obtain ⟨suffix,he⟩ := t.before
    have idx := congrArg (fun u : List ℕ => u[t.seen.length]?) he
    have len : t.seen.length < n t.w := by
      simpa only [l,List.length_range,List.length_append,List.length_singleton,Nat.succ_le_iff]
        using t.before.length_le
    simp [List.append_assoc,l,len] at idx
    exact idx
  let f := fun t : Tick l => (⟨t.w,t.item,List.mem_range.mp t.mem⟩ : Lap n)
  have old : Runs c (fun t => iterInput e n a (f t)) := by
    apply (Runs.input c).congr
    intro t
    simp only [c,stepInput,iterInput,f,s,item t]
  have step : Runs c (fun t => s t.w (t.seen ++ [t.item])) :=
    (next.base (p := f) old).congr fun t => by simp [f,s,item t]
  refine (Scan.fold h.range.records s init step size ?_).congr ?_
  · intro x u hu
    exact cost x _ (by simpa using hu.length_le)
  · intro x
    simp [s]

theorem bits_bools (w : List Bool) : bits w ≤ w.length * (2*1+1) :=
  bits_list le_rfl (fun b _ => by cases b <;> exact le_rfl)

end SAP.Runtime
