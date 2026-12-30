/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTinyBase

@[expose] public section

/-!
# Algorithm for the second score of the SAP bound

For each fixed shift compute the gap table, add successively smaller
groups of positive marks, and optimize the remaining zero marks. No
comparison task set, division or arrangement is supplied to the solver.
-/
namespace SAP.Quantitative.Cutoff
open Cells Finset Tiny.Layer

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)

def secondOutputs : List (Answer ι) :=
  let T := Board.clock X ids hn all
  let base := seed X k ids hn all T
  (List.range n).map fun a => run T (radius X k) (radius_small X k) a base

theorem second_length : (secondOutputs X k ids hn all).length = n := by
  rw [secondOutputs,List.length_map,List.length_range]

theorem second_valid (b : Answer ι) (hb : b ∈ secondOutputs X k ids hn all) : X.Valid b := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
  exact run_valid _ _ _ a _ (seed_valid X k ids hn all _ a)

theorem second_solve_at (τ : ℚ) (ht : τ ≤ 1/2^2000)
    (s : Finset ι) (h : Retained X k s) (hs : X.Feasible s) :
    ∃ b ∈ secondOutputs X k ids hn all,
      (1-6*e)*({classes X k s with τ := τ} : Classes ι).rowB ≤ X.value b.tasks := by
  let P := {classes X k s with τ := τ}
  let T := Board.clock X ids hn all
  let base := seed X k ids hn all T
  obtain ⟨y,hy⟩ := hs
  obtain ⟨a,ha,hk⟩ := Tiny.shift P
  obtain ⟨z,hz⟩ := Tiny.divide (P := P) hy
  let b := run T (radius X k) (radius_small X k) a base
  have hc : credit T (payment P) 0 (Fintype.card ι) =
      (1-e)^2*(X.value P.M/2 + X.value P.I) := by
    have hu (t : Finset ι) : t.filter (contained T 0 (Fintype.card ι)) = t :=
      filter_true_of_mem fun i _ => ⟨Nat.zero_le _,T.ends i⟩
    exact (pay_interval X k T s 0 (Fintype.card ι)).trans (by rw [hu,hu]; rfl)
  have hv := run_score (P := P) (T := T) (base := base) (w := payment P) hy (radius_small X k)
    ht hz ha (pay_open X k s hy) (seed_valid X k ids hn all _ a)
    (fun l u _ _ => seed_score X k ids hn all T s h hy l u)
  refine ⟨b,List.mem_map.mpr ⟨a,List.mem_range.mpr (mem_range.mp ha),rfl⟩,second_bound P hc.ge hk ?_⟩
  rw [← mul_assoc (1-11*η)]
  exact hv

theorem second_solve (s : Finset ι) (h : Retained X k s) (hs : X.Feasible s) :
    ∃ b ∈ secondOutputs X k ids hn all,
      (1-6*e)*(classes X k s).rowB ≤ X.value b.tasks :=
  second_solve_at X k ids hn all σ sigma_bound s h hs

omit [Fintype ι] [DecidableEq ι] in
theorem score_B (P : Classes ι) (hp : 0 < P.X.value P.s) :
    (P.mass hp).B * (P.X.value P.s:ℝ) = 3*(P.rowB:ℝ) := by
  have hv : (P.X.value P.s:ℝ) ≠ 0 := (Rat.cast_pos.mpr hp).ne'
  simp only [Mass.B,Classes.mass,Classes.rowB,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,
    add_mul,div_right_comm (3 * _ : ℝ) (P.X.value P.s : ℝ) 2,div_mul_cancel₀ _ hv]
  ring

theorem second_score_at (τ : ℚ) (hτ : τ ≤ 1/2^2000)
    (s : Finset ι) (h : Retained X k s) (hs : X.Feasible s)
    (hp : 0 < X.value s) :
    Covers X s (secondOutputs X k ids hn all) (({classes X k s with τ := τ} : Classes ι).mass hp).B := by
  obtain ⟨b,hb,hv⟩ := second_solve_at X k ids hn all τ hτ s h hs
  let P := {classes X k s with τ := τ}
  have hl : P.rowB ≤ P.X.value P.s := by
    unfold Classes.rowB
    linarith only [P.parts,P.X.value_nonneg P.M,P.X.value_nonneg P.J]
  have he : (0:ℝ) ≤ f := by norm_num [f]
  have ht : (0:ℝ) < P.X.value P.s := Rat.cast_pos.mpr hp
  have hv' : (1-6*f)*(P.rowB:ℝ) ≤ P.X.value b.tasks := by
    rw [← cast_e]
    exact_mod_cast hv
  refine ⟨b,hb,?_⟩
  change ((P.mass hp).B - 2^16*f)*(P.X.value P.s:ℝ) ≤ 3*(P.X.value b.tasks:ℝ)
  rw [sub_mul]
  linarith only [score_B P hp,hv',mul_nonneg he ht.le,mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ) |>.mpr hl) he]

theorem second_score (s : Finset ι) (h : Retained X k s) (hs : X.Feasible s)
    (hp : 0 < X.value s) :
    Covers X s (secondOutputs X k ids hn all) ((classes X k s).mass hp).B :=
  second_score_at X k ids hn all σ sigma_bound s h hs hp

end SAP.Quantitative.Cutoff
