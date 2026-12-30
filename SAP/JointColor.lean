/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Basic

@[expose] public section

/-! A list of two-colorings with a quarter of the trials separating
any two specified indices in any prescribed order. -/
namespace SAP.Joint
open Finset
variable {ι : Type}

namespace Color
abbrev Paint := ℕ → Bool
def rise (b : Bool) (f : Paint) (n : ℕ) :=
  if n % 2 = 0 then f (n/2) else (b ^^ f (n/2))

def had : ℕ → List Paint
  | 0 => [fun _ => false]
  | d+1 => (had d).map (rise false) ++ (had d).map (rise true)

theorem size (d : ℕ) : (had d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [had,ih,pow_succ,mul_two]

theorem opposite {α : Type} (L : List α) (f : α → Bool) :
    L.countP f + L.countP (fun i => !f i) = L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    cases h : f i <;> simp only [List.countP_cons,h,List.length_cons,Bool.not_false,
      Bool.not_true,ite_true,Bool.false_eq_true,ite_false] <;> omega

def diff (i j : ℕ) (f : Paint) := f i ^^ f j

theorem balanced {d i j : ℕ} (hi : i < 2^d) (hj : j < 2^d) (ne : i ≠ j) :
    2*(had d).countP (diff i j) = (had d).length := by
  induction d generalizing i j with
  | zero => simp only [pow_zero] at hi hj; omega
  | succ d ih =>
    rw [had,List.countP_append,List.length_append,List.length_map,List.length_map,
      List.countP_map,List.countP_map]
    rw [pow_succ] at hi hj
    have e : diff i j ∘ rise false = diff (i/2) (j/2) := by
      funext f
      simp [Function.comp,diff,rise]
    rw [e]
    by_cases h : i%2 = j%2
    · have h' : diff i j ∘ rise true = diff (i/2) (j/2) := by
        funext f
        simp [Function.comp,diff,rise,h]
        split <;> cases f (i/2) <;> cases f (j/2) <;> rfl
      rw [h',mul_add,ih (by omega) (by omega) (by omega)]
    · have h' : diff i j ∘ rise true = fun f => !(diff (i/2) (j/2) f) := by
        funext f
        simp only [Function.comp,diff,rise]
        split <;> split <;> try omega
        all_goals cases f (i/2) <;> cases f (j/2) <;> rfl
      rw [h',opposite,two_mul]

end Color
end SAP.Joint
