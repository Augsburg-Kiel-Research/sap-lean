/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeLong

@[expose] public section

/-!
# A linear-size family of pairwise independent reflections

Take the parities of all subsets of the binary digits, then include
both global flips. A pair of distinct indices sees each requested pair
of values in a quarter of the list.
-/
namespace SAP.Quantitative.Rows.Long

def evenMask (f : ℕ → Bool) (i : ℕ) := f (i/2)
def oddMask (f : ℕ → Bool) (i : ℕ) := if i%2 = 0 then f (i/2) else !(f (i/2))

def masks : ℕ → List (ℕ → Bool)
  | 0 => [fun _ => false]
  | m+1 =>
    let l := masks m
    l.map evenMask ++ l.map oddMask

def colors (n : ℕ) : List (Fin n → Bool) :=
  let l := masks (n.log2+1)
  (l.map fun f i => f i.val) ++ (l.map fun f i => !(f i.val))

theorem masks_length (m : ℕ) : (masks m).length = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [masks,ih,pow_succ,mul_two]

theorem colors_length {n : ℕ} (hn : 0 < n) :
    0 < (colors n).length ∧ (colors n).length ≤ 4*n := by
  simp only [colors,List.length_append,List.length_map,masks_length,pow_succ]
  have h := Nat.log2_self_le hn.ne'
  have hp : 0 < 2 ^ n.log2 := by positivity
  omega

theorem parity {m i j : ℕ} (hi : i < 2^m) (hj : j < 2^m) (ne : i ≠ j) (g : Bool → ℚ) :
    ((masks m).map fun f => g (f i == f j)).sum =
      ((masks m).length:ℚ)*((g true + g false)/2) := by
  induction m generalizing i j with
  | zero => norm_num at hi hj; omega
  | succ m ih =>
    rw [pow_succ] at hi hj
    simp only [masks,List.map_append,List.map_map,List.sum_append,
      List.length_append,List.length_map,Nat.cast_add,Function.comp_def,← List.sum_map_add]
    by_cases h : i%2 = j%2
    · have h' (f : ℕ → Bool) : (oddMask f i == oddMask f j) = (f (i/2) == f (j/2)) := by
        unfold oddMask
        rw [h]; split <;> simp
      simp only [h', evenMask,List.sum_map_add]
      rw [ih (i := i/2) (j := j/2) (by omega) (by omega) (by omega)]
      ring
    · have h' (f : ℕ → Bool) :
          g (evenMask f i == evenMask f j) + g (oddMask f i == oddMask f j) = g true + g false := by
        unfold evenMask oddMask
        split_ifs <;> first | omega | (cases f (i/2) <;> cases f (j/2) <;> simp [add_comm])
      simp only [h',List.map_const', List.sum_replicate,nsmul_eq_mul]
      ring

theorem pair_average {n : ℕ} {a b : Fin n} (hne : a ≠ b) (x y : Bool) (v : ℚ) :
    ((colors n).map fun c => if c a = x then (if c b = y then v else 0) else 0).sum =
      ((colors n).length:ℚ)*(v/4) := by
  have ha := a.isLt.trans Nat.lt_log2_self
  have hb := b.isLt.trans Nat.lt_log2_self
  let g (t : Bool) := if t = (x == y) then v else 0
  have hh (f : ℕ → Bool) :
      (if f a = x then (if f b = y then v else 0) else 0) +
      (if (!f a) = x then (if (!f b) = y then v else 0) else 0) = g (f a == f b) := by
    unfold g
    cases x <;> cases y <;> cases f a <;> cases f b <;> simp
  have hg : g true + g false = v := by
    unfold g; cases (x == y) <;> simp
  simp only [colors,List.map_append,List.map_map,List.sum_append,List.length_append,
    List.length_map,Nat.cast_add,Function.comp_def,← List.sum_map_add,hh]
  rw [parity ha hb (fun he => hne (Fin.ext he)),hg]
  ring

end SAP.Quantitative.Rows.Long
