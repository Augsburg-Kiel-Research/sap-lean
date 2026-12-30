/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerSpectrum

@[expose] public section

/-! # Influence inequalities for edge averages -/

namespace SAP.Lower
open Finset
noncomputable section

namespace avg
variable {A : Type} [Fintype A]

theorem mono {g f : A → ℝ} (h : ∀ a, g a ≤ f a) : avg g ≤ avg f :=
  mul_le_mul_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

theorem bound {g : A → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ a, g a ≤ K) : avg g ≤ K := by
  cases isEmpty_or_nonempty A with
  | inl ha => simpa [avg] using hK
  | inr ha => exact (mono h).trans (const _).le

theorem sq_le (g : A → ℝ) : avg g ^ 2 ≤ avg fun a => g a ^ 2 := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  cases isEmpty_or_nonempty A with
  | inl ha => simp [avg]
  | inr ha =>
    have hp := Fintype.card_ne_zero (α := A)
    unfold avg
    field_simp
    linarith

end avg

namespace Cube
variable {A L : Type} [Fintype A] [Fintype L] [DecidableEq L]

theorem coeff_avg (g : A → Cube L → ℝ) (a : Cube L) :
    coeff (fun y => avg fun p => g p y) a = avg fun p => coeff (g p) a := by
  unfold coeff
  rw [avg.sum]
  exact sum_congr rfl fun y _ => (avg.mul _ _).symm

theorem influence_avg (g : A → Cube L → ℝ) (h : ℕ) (i : L) :
    influence h (fun y => avg fun p => g p y) i ≤ avg fun p => influence h (g p) i := by
  unfold influence
  rw [avg.sum]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : a i = true ∧ h ≤ degree a
  · simp only [ha,coeff_avg]
    exact avg.sq_le _
  · simp [ha,avg]

end Cube

namespace Game
open Cube
variable {E U V L : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype L]
    [DecidableEq U] [DecidableEq L] (G : Game E U V L) (Δ s : ℕ)

def fRight (a : Finset ℕ) (v : V) : Cube L → ℝ := smooth s (response a v)

omit [Fintype U] in
theorem convex (a : Finset ℕ) (u : U) (h : ℕ) (i : L) :
    influence h (G.fLeft s a u) i ≤ avg fun e : G.Fiber u =>
      influence h (fRight s a (G.right e.val)) (G.perm e.val i) := by
  let g := fun e : G.Fiber u => fRight s a (G.right e.val) ∘ permute (G.perm e.val)
  refine (influence_avg g h i).trans (le_of_eq ?_)
  exact avg.congr fun e => influence_permute _ _ h i

theorem convex_mass (a : Finset ℕ) (u : U) (h : ℕ) (i : L) :
    G.mass (G.weight Δ) u * influence h (G.fLeft s a u) i ≤
      ∑ e with G.left e = u,
        G.weight Δ e * influence h (fRight s a (G.right e)) (G.perm e i) := by
  rw [← G.mass_avg Δ u (fun e => influence h (fRight s a (G.right e)) (G.perm e i))]
  exact mul_le_mul_of_nonneg_left (G.convex s a u h i)
    (sum_nonneg fun e _ => G.weight_nonneg Δ e)

omit [Fintype E] [Fintype U] [DecidableEq U] in
theorem total_right (hs : 0 < s) {h : ℕ} {K : ℝ} (hK : 0 ≤ K) (hd : Decay s h K)
    (a : Finset ℕ) (v : V) : ∑ i, influence h (fRight (L := L) s a v) i ≤ K := by
  exact total hs hK hd (response (L := L) a v) (fun y => by
    unfold response Enumeration.indicator;split <;> simp)

omit [Fintype U] in
theorem total_left (hs : 0 < s) {h : ℕ} {K : ℝ} (hK : 0 ≤ K) (hd : Decay s h K)
    (a : Finset ℕ) (u : U) : ∑ i, influence h (G.fLeft s a u) i ≤ K := by
  refine le_trans (sum_le_sum fun i _ => G.convex s a u h i) ?_
  rw [←avg.sum]
  refine avg.bound hK fun e => ?_
  rw [(G.perm e.val).sum_comp (influence h (fRight s a (G.right e.val)))]
  exact total_right s hs hK hd a _

end Game
end
end SAP.Lower
