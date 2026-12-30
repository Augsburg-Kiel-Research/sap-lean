/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointColor
public import SAP.Dyadic

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

namespace Color

def pair (i j : ℕ) (f : Paint) := f i && !(f j)
def swap (f : Paint) (i : ℕ) := !(f i)
def family (n : ℕ) :=
  let L := had (Nat.log 2 n + 1)
  L ++ L.map swap

theorem flip_count (L : List Paint) (i j : ℕ) :
    (L ++ L.map swap).countP (pair i j) = L.countP (diff i j) := by
  rw [List.countP_append,List.countP_map]
  induction L with
  | nil => rfl
  | cons f L ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    have he : (if pair i j f then 1 else 0) +
        (if (pair i j ∘ swap) f then 1 else 0) = (if diff i j f then 1 else 0) := by
      simp only [Function.comp,pair,swap,diff]
      have all (a b : Bool) : (if a && !b then 1 else 0) + (if !a && !!b then 1 else 0) =
          (if a ^^ b then 1 else 0) := by cases a <;> cases b <;> rfl
      exact all (f i) (f j)
    omega

theorem count {n i j : ℕ} (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    4*(family n).countP (pair i j) = (family n).length := by
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have he := balanced (d := Nat.log 2 n + 1) (hi.trans hn) (hj.trans hn) ne
  simp only [family,flip_count,List.length_append,List.length_map]
  omega

theorem family_size (n : ℕ) : 0 < (family n).length ∧ (family n).length ≤ 4*(n+1) := by
  simp only [family,List.length_append,List.length_map,size,pow_succ]
  constructor
  · positivity
  · by_cases h : n = 0
    · simp [h]
    have := Nat.pow_log_le_self 2 h
    omega

end Color
end SAP.Joint
