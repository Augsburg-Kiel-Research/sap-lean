/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBook

@[expose] public section

/-! A common denominator for the backward computation. We bound its
binary length even if all individual denominators are coprime. -/
namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}

def modulus (l : List ℚ) := (l.map Rat.den).prod
def digits (l : List ℚ) := bits l * (l.length+1)

theorem modulus_pos (l : List ℚ) : 0 < modulus l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons a l ih => exact Nat.mul_pos a.pos ih

theorem modulus_le (l : List ℚ) : modulus l ≤ 2 ^ digits l := by
  have aux (u : List ℚ) (hu : u ⊆ l) : modulus u ≤ (2 ^ bits l)^u.length := by
    induction u with
    | nil => simp [modulus]
    | cons a u ih =>
      rw [List.length_cons,pow_succ']
      have ha := bits_mem (hu List.mem_cons_self)
      exact Nat.mul_le_mul ((den_lt_two_pow_length_encRat a).le.trans
        (Nat.pow_le_pow_right (by decide) ha)) (ih fun _ he => hu (List.mem_cons_of_mem _ he))
  rw [digits,pow_mul]
  exact (aux l (by simp)).trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))

theorem common {q : ℚ} {l : List ℚ} (h : q ∈ l) :
    Bounded (modulus l) (2 ^ digits l) q := by
  refine ⟨List.dvd_prod (List.mem_map_of_mem h (f := Rat.den)),?_⟩
  have hh : bits q ≤ digits l :=
    (bits_mem h).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hn : q.num.natAbs ≤ 2 ^ digits l :=
    (natAbs_num_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by decide) hh)
  have he : |q| * (q.den : ℚ) ≤ ((2^digits l:ℕ):ℚ) := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q.den),← abs_mul,Rat.mul_den_eq_num,
      ← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast hn
  exact (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast q.pos)).trans he

def sizeBound (n b : ℕ) := 2*((b+1)*(n+1)+b+1) + (b*(n+1)+1) + 3

theorem size_mono {n m : ℕ} (h : n ≤ m) (b : ℕ) : sizeBound n b ≤ sizeBound m b := by
  have h₁ := Nat.mul_le_mul_left b (Nat.add_le_add_right h 1)
  have h₂ := Nat.mul_le_mul_left (b+1) (Nat.add_le_add_right h 1)
  unfold sizeBound
  omega

theorem entry_bits {n : ℕ} {l : List ℚ} {q : ℚ}
    (h : Bounded (modulus l^(n+1)) ((n+1)*(2 ^ digits l)) q) :
    bits q ≤ sizeBound n (digits l) := by
  obtain ⟨hd,hn⟩ := h.bits (modulus_pos l) (modulus_le l) le_rfl
  have hh := length_encRat_le q hn.le hd
  rw [Nat.size_pow,Nat.size_pow] at hh
  exact hh

end SAP.Runtime.Policy
