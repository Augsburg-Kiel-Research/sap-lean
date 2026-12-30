/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TinyPath

@[expose] public section

/-! Delete a single block of 306 indices in each period. Integers and
Euclidean division cover marks of arbitrary scale, including below one. -/
namespace SAP.Tiny
open Finset Quantitative.Cutoff

theorem shifts_pos : 0 < n := by norm_num [n]

def omitted (k : ℤ) := ((k / 306 + 1) % (n:ℤ)).toNat
def group (a : ℕ) (k : ℤ) := (k / 306 - a) / (n:ℤ)
def first (a : ℕ) (g : ℤ) := 306 * (a + (n:ℤ)*g)

theorem omitted_mem (k : ℤ) : omitted k ∈ range n := by
  have hn : (0:ℤ) < n := by exact_mod_cast shifts_pos
  exact mem_range.mpr (by unfold omitted; have := Int.emod_lt_of_pos (k / 306 + 1) hn; omega)

theorem bounds (a : ℕ) (k : ℤ) :
    first a (group a k) ≤ k ∧ k < first a (group a k + 1) := by
  have hn : (0:ℤ) < n := by exact_mod_cast shifts_pos
  have hm := Int.emod_add_mul_ediv (k/306-a) n
  have hl := Int.emod_nonneg (k/306-a) hn.ne'
  have hu := Int.emod_lt_of_pos (k/306-a) hn
  unfold first group
  rw [mul_add (n:ℤ),mul_one]
  omega

theorem retained {a : ℕ} (ha : a ∈ range n) {k : ℤ} (h : omitted k ≠ a) :
    k < first a (group a k+1)-306 := by
  by_contra! h'
  have hu := (bounds a k).2
  unfold first at hu h'
  have he : k/306 + 1 = a + (n:ℤ)*(group a k+1) := by omega
  apply h
  have ha' : (a:ℤ) < n := by exact_mod_cast mem_range.mp ha
  rw [omitted,he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) ha',Int.toNat_natCast]

theorem separated {k l : ℤ} {a : ℕ} (ha : a ∈ range n) (h : omitted k ≠ a)
    (fr : group a k < group a l) : k + 306 < l := by
  have hl : first a (group a k + 1) ≤ first a (group a l) :=
    mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (show group a k + 1 ≤ group a l by omega)
        (Int.natCast_nonneg n)) _) (by norm_num)
  have := retained ha h
  have := (bounds a l).1
  omega

variable {ι : Type} (P : Classes ι)
def kept (a : ℕ) := P.S.filter fun i => omitted (level (P.room i)) ≠ a

theorem shift :
    ∃ a ∈ range n, (1-e)*P.X.value P.S ≤ P.X.value (kept P a) := by
  let lost (a : ℕ) := ∑ i ∈ P.S, if omitted (level (P.room i)) = a then P.X.profit i else 0
  have avg : ∑ a ∈ range n, lost a ≤ ∑ _a ∈ range n, e*P.X.value P.S := by
    unfold lost
    rw [sum_comm,sum_const,card_range,nsmul_eq_mul,←mul_assoc,
      show (n:ℚ)*e = 1 from trial.unit,one_mul]
    exact le_of_eq (sum_congr rfl fun i _ => sum_ite_eq_of_mem _ _ _ (omitted_mem _))
  obtain ⟨a,ha,hl⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr shifts_pos.ne') avg
  have sum : lost a + P.X.value (kept P a) = P.X.value P.S := by
    unfold lost kept Classes.S Instance.value
    rw [← sum_filter]
    exact sum_filter_add_sum_filter_not _ _ _
  exact ⟨a,ha,by linarith⟩

end SAP.Tiny
