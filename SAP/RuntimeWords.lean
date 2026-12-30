/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeIteration

@[expose] public section

/-! # Enumerating binary counter words up to logarithmic depth -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {n : Ω → ℕ} {a : Ω → ℕ → A}


private theorem words_width {j : ℕ} {u : List Bool} (h : u ∈ Counter.words j) :
    u.length = j := by
  induction j generalizing u with
  | zero => simp [Counter.words] at h; simp [h]
  | succ j ih =>
    obtain ⟨w,hw,hm⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl|rfl <;> simp [ih hw]

theorem Runs.twoPow (h : Runs e n) (hb : Bound e (fun x => 2^(n x))) :
    Runs e (fun x => 2^(n x) : Ω → ℕ) := by
  apply h.iter (fun _ i => 2^i) (.const 1) _ hb
  · intro x i hi
    rw [bits_nat]
    exact Nat.pow_le_pow_right (by decide) hi
  · exact (Runs.prev.times (.const 2)).congr fun _ => (pow_succ _ _).symm

theorem Runs.words (h : Runs e n) (hb : Bound e (fun x => 2^(n x))) :
    Runs e (fun x => Counter.words (n x)) := by
  have b := h.bound.mul (.const (2*1+1))
  have size := hb.mul (((PolyBounded.const 2).mul b).add (.const 1))
  refine h.iter (fun _ i => Counter.words i) (.const [[]]) ?_ size ?_
  · simp only [Counter.words]
    apply Runs.selectMany Runs.prev
    exact ((Runs.const true).cons Runs.slot).cons (((Runs.const false).cons Runs.slot).single)
  · intro x i hi
    apply bits_list
    · rw [Counter.words_length]
      exact Nat.pow_le_pow_right (by decide) hi
    · intro u hu
      exact (bits_bools u).trans (Nat.mul_le_mul_right _ ((words_width hu).le.trans hi))

end SAP.Runtime
