/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeLarge

@[expose] public section

/-! Splitting on the column count compiles a bounded family of fixed-width algorithms into a single machine. -/
namespace SAP.Runtime


variable {Ω : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {k : Ω → ℕ} {f : Ω → A}

theorem Runs.byCount (h : Runs e k) (K : ℕ) (bound : ∀ x, k x ≤ K)
    (step : ∀ c : ℕ, Runs (fun u : {x // k x = c} => e u) (fun u => f u)) : Runs e f := by
  induction K generalizing Ω with
  | zero =>
    exact (step 0).reindex (fun x => ⟨x,Nat.eq_zero_of_le_zero (bound x)⟩)
  | succ K ih =>
    apply Runs.split (h.equal (.const (K+1))) (step (K+1))
    let v := fun u : {x // k x ≠ K+1} => u.val
    apply ih (h.reindex v)
    · intro u
      exact Nat.le_of_lt_succ (lt_of_le_of_ne (bound u) u.property)
    intro c
    exact (step c).reindex (fun u : {z // k (v z) = c} => ⟨v u,u.property⟩)

end SAP.Runtime
