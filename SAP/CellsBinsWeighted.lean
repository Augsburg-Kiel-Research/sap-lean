/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsAverage

@[expose] public section

/-! The joint expected net profit, charging each exceptional tall and ordinary small label at most once. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

open Lower (avg)
namespace Sample

variable {B : Finset ℤ} {L : ℕ} [NeZero L]

theorem exclude {i : ℤ} (hi : i ∈ B) {W : Finset ℤ} (hw : i ∉ W) {n : ℕ} (hn : W.card ≤ n) :
    price L - n * (price L * price L) ≤
      avg fun c : B → Fin L => ind (color c i ∧ ∀ j ∈ W, ¬color c j) := by
  have loss : (avg fun c : B → Fin L => ∑ j ∈ W, ind (color c i ∧ color c j)) ≤
      n * (price L * price L) := by
    rw [sum]
    refine le_trans (sum_le_sum (g := fun _ => price L * price L)
      (fun j hj => two hi (fun e => hw (e.symm ▸ hj)))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (mul_self_nonneg _)
  apply (sub_le_sub (hit hi).ge loss).trans
  rw [←sub]
  apply mono
  intro c
  by_cases hc : color c i
  · by_cases h : ∀ j ∈ W, ¬color c j
    · rw [ind_true hc,ind_true ⟨hc,h⟩]
      exact sub_le_self _ (sum_nonneg fun _ _ => pos _)
    · push Not at h
      have e : ∃ j ∈ W, color c i ∧ color c j := h.imp fun j hj => ⟨hj.1,hc,hj.2⟩
      have hu := union_bound W (fun j => color c i ∧ color c j)
      rw [ind_true e] at hu
      rw [ind_true hc]
      exact (sub_nonpos.mpr hu).trans (pos _)
  rw [ind_false hc]
  exact (sub_le_self _ (sum_nonneg fun _ _ => pos _)).trans (pos _)

theorem any_hit {W : Finset ℤ} {n : ℕ} (hn : W.card ≤ n) :
    (avg fun c : B → Fin L => ind (∃ j ∈ W, color c j)) ≤ n * price L := by
  refine (mono (fun c : B → Fin L => union_bound W (color c))).trans ?_
  rw [sum]
  refine le_trans (sum_le_sum (g := fun _ => price L)
    (fun j _ => at_most j)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by unfold price; positivity)

variable {ι : Type} (P : Classes ι) {U : Finset ι}

def atom (i : ι) : ℝ := 3 * P.X.profit i / P.X.value P.s

theorem atom_nonneg (hp : 0 < P.X.value P.s) (i : ι) : 0 ≤ atom P i :=
  div_nonneg (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr (P.X.profit_nonneg i)))
    (Rat.cast_nonneg.mpr hp.le)

theorem atoms (V : Finset ι) : wt P V = ∑ i ∈ V, atom P i := by
  simp only [atom,wt,Cutoff.share,Instance.value,Rat.cast_sum,div_eq_mul_inv,←sum_mul,←mul_sum]

theorem atoms_filter (V : Finset ι) (g : ι → Prop) [DecidablePred g] :
    wt P (V.filter g) = ∑ i ∈ V, atom P i * ind (g i) := by
  rw [atoms P,sum_filter]
  exact sum_congr rfl fun i _ => by by_cases h : g i <;> simp [h,ind]

theorem upper {A : Type} [Fintype A] (hp : 0 < P.X.value P.s) (g : A → ι → Prop)
    [∀ a, DecidablePred (g a)] {r : ℝ} (h : ∀ i ∈ U, (avg fun a => ind (g a i)) ≤ r) :
    (avg fun a => wt P (U.filter (g a))) ≤ r * wt P U := by
  simp only [atoms_filter P,sum,mul]
  rw [atoms P,mul_comm,sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (atom_nonneg P hp i)

theorem lower {A : Type} [Fintype A] (hp : 0 < P.X.value P.s) (g : A → ι → Prop)
    [∀ a, DecidablePred (g a)] {r : ℝ} (h : ∀ i ∈ U, r ≤ avg fun a => ind (g a i)) :
    r * wt P U ≤ avg fun a => wt P (U.filter (g a)) := by
  simp only [atoms_filter P,sum,mul]
  rw [atoms P,mul_comm,sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (atom_nonneg P hp i)

theorem choose (hp : 0 < P.X.value P.s) (L : ℕ) [NeZero L]
    (F S A : Finset ι) (k l : ι → ℤ) (W V : ι → Finset ℤ)
    (m n : ℕ) (hw : ∀ i ∈ F, k i ∉ W i ∧ (W i).card ≤ m)
    (hv : ∀ i ∈ A, (V i).card ≤ n) :
    ∃ c : ℤ → Prop,
      (price L - m * (price L * price L)) * wt P F - price L * wt P S -
        n * price L * wt P A ≤
      wt P (F.filter fun i => c (k i) ∧ ∀ j ∈ W i, ¬ c j) -
        wt P (S.filter fun i => c (l i)) -
        wt P (A.filter fun i => ∃ j ∈ V i, c j) := by
  let B := F.image k
  let f (c : B → Fin L) (i : ι) := color c (k i) ∧ ∀ j ∈ W i, ¬color c j
  let g (c : B → Fin L) (i : ι) := color c (l i)
  let v (c : B → Fin L) (i : ι) := ∃ j ∈ V i, color c j
  let u (c : B → Fin L) := wt P (F.filter (f c)) - wt P (S.filter (g c)) -
    wt P (A.filter (v c))
  obtain ⟨c,hc⟩ := extract u
  refine ⟨color c,le_trans ?_ hc⟩
  unfold u
  rw [sub,sub]
  exact sub_le_sub (sub_le_sub (lower P hp f (fun i hi =>
    exclude (mem_image_of_mem k hi) (hw _ hi).1 (hw _ hi).2))
    (upper P hp g (fun _ _ => at_most _)))
    (upper P hp v (fun _ hi => any_hit (hv _ hi)))

end Sample
end
end SAP.Quantitative.Saturation
