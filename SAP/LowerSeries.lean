/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerMeans

@[expose] public section

/-! # Exact and outward-rounded alternating series -/

namespace SAP.Lower.Box
noncomputable section

def magnitude (u x : ℝ) : ℕ → ℝ
  | 0 => u
  | k+1 => magnitude u x k*x/(k+1:ℝ)

def term (u x : ℝ) (d : ℕ → ℕ) (k : ℕ) := magnitude u x k / d k

def partialSum (u x : ℝ) (d : ℕ → ℕ) : ℕ → ℝ
  | 0 => u
  | k+1 => if (k+1)%2 = 1 then partialSum u x d k - term u x d (k+1)
             else partialSum u x d k + term u x d (k+1)

variable {u x : ℝ} {a b : Box} {d : ℕ → ℕ}

theorem magnitude_nonneg (hu : 0 ≤ u) (hx : 0 ≤ x) (k : ℕ) : 0 ≤ magnitude u x k := by
  induction k with
  | zero => exact hu
  | succ k ih => rw [magnitude];positivity

theorem term_mono (hu : 0 ≤ u) (hx : 0 ≤ x) (hl : x ≤ 1) (hm : Monotone d)
    (hd : d 0 = 1) (k : ℕ) : term u x d (k+1) ≤ term u x d k := by
  have he : (0:ℝ) < d k := by exact_mod_cast (show 0 < d k by
    have := hm (Nat.zero_le k); omega)
  have hn := magnitude_nonneg hu hx k
  unfold term
  refine div_le_div₀ hn ?_ he (by exact_mod_cast hm (Nat.le_succ k))
  rw [magnitude,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (α := ℝ) k)]) hn

theorem partial_nonneg (hu : 0 ≤ u) (hx : 0 ≤ x) (hl : x ≤ 1) (hm : Monotone d)
    (hd : d 0 = 1) (k : ℕ) :
    0 ≤ partialSum u x d k ∧ (k%2 = 0 → term u x d k ≤ partialSum u x d k) := by
  induction k with
  | zero => simp [partialSum,term,magnitude,hd,hu]
  | succ k ih =>
    rw [partialSum]
    split
    · exact ⟨sub_nonneg.mpr ((term_mono hu hx hl hm hd k).trans (ih.2 (by omega))),by omega⟩
    · have hp : 0 ≤ term u x d (k+1) :=
        div_nonneg (magnitude_nonneg hu hx _) (Nat.cast_nonneg _)
      exact ⟨add_nonneg ih.1 hp,fun _ => le_add_of_nonneg_left ih.1⟩

def run (n : ℕ) (u x : Box) (divisor : ℕ → ℕ) :=
  (List.range n).foldl (fun p i =>
    let k := i+1
    let a := p.2*x/ofNat k
    let t := a / ofNat (divisor k)
    (if k%2 = 1 then p.1-t else p.1+t, a)) (u,u)

theorem Holds.div_nat (ha : a.Holds u) (n : ℕ) (hn : 0 < n) :
    (a/ofNat n).Holds (u/n) :=
  ha.div (nat_holds n) (Nat.mul_pos hn (by norm_num [scale]))

theorem run_holds (ha : a.Holds u) (hb : b.Holds x) (hl : x ≤ 1) (hm : Monotone d)
    (hd : d 0 = 1) (k : ℕ) :
    (run k a b d).1.Holds (partialSum u x d k) ∧ (run k a b d).2.Holds (magnitude u x k) := by
  induction k with
  | zero => exact ⟨ha,ha⟩
  | succ k ih =>
    let m := (run k a b d).2*b/ofNat (k+1)
    have hmag : m.Holds (magnitude u x (k+1)) := by
      rw [magnitude,← Nat.cast_add_one]
      exact (ih.2.mul hb).div_nat _ (Nat.succ_pos k)
    have ht := hmag.div_nat (d (k+1)) (by have := hm (Nat.zero_le (k+1));omega)
    unfold run
    rw [List.range_succ,List.foldl_append]
    refine ⟨?_,hmag⟩
    change (if (k+1)%2=1 then (run k a b d).1-m/ofNat (d (k+1))
      else (run k a b d).1+m/ofNat (d (k+1))).Holds _
    rw [partialSum]
    split
    · exact ih.1.sub ht ((term_mono ha.nonneg hb.nonneg hl hm hd k).trans
        ((partial_nonneg ha.nonneg hb.nonneg hl hm hd k).2 (by omega)))
    · exact ih.1.add ht

theorem series_holds (ha : a.Holds u) (hb : b.Holds x) (hl : x ≤ 1) (hm : Monotone d)
    (hd : d 0 = 1) (n : ℕ) (hn : 0 < n)
    {z : ℝ} (hz : partialSum u x d (2*n-1) ≤ z ∧ z ≤ partialSum u x d (2*n)) :
    (series n a b d).Holds z := by
  obtain ⟨hl',hu⟩ := run_holds ha hb hl hm hd (2*n-1)
  have he : 2*n-1+1 = 2*n := by omega
  have he' : partialSum u x d (2*n) = partialSum u x d (2*n-1) + term u x d (2*n) := by
    conv_lhs => rw [←he,partialSum]
    rw [he,ite_eq_right (by omega)]
  have hmag := (hu.mul hb).div_nat (2*n) (by omega)
  have hm' : magnitude u x (2*n-1)*x/((2*n:ℕ):ℝ) = magnitude u x (2*n) := by
    conv_rhs => rw [←he,magnitude,←Nat.cast_add_one,he]
  rw [hm'] at hmag
  have ht := hmag.div_nat (d (2*n)) (by have := hm (Nat.zero_le (2*n));omega)
  exact hull_holds hl' (hl'.add ht) hz.1 (by rw [he'] at hz;exact hz.2)

end
end SAP.Lower.Box
