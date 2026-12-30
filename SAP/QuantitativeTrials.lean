/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Exact
public import SAP.QuantitativeTransport

@[expose] public section

/-!
# From a finite family of comparison algorithms to the explicit factor

`Comparisons` specifies the profit inequalities required of the geometric
algorithms. The result is conditional on these inequalities and feasibility
of the individual outputs. No running-time claim is made here.
-/
namespace SAP.Quantitative

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {ι : Type}

/-- The output list must cover the three initial scores. For near equality
the extra scores depend on the tall profit. `covers` is instantiated below
using the profit of actual candidates in a given list. -/
structure Comparisons (ι : Type) (covers : ℝ → Prop) where
  q : Mass
  first : covers q.A
  second : covers q.B
  third : covers q.C
  leaves : q.Near → q.H ≤ 1/2^32 → ∃ t : Leaves ι q,
    covers t.shiftScore ∧ covers t.leafScore ∧ ∀ j ∈ range 7, covers (t.blockScore j)
  transport : q.Near → 1/2^32 < q.H → ∃ t : Transport q,
    t.Scores covers ∧ (t.Low → ∃ u : Recovery q.H t.x t.Y t.base,
      covers u.easy ∧ covers u.owner)

theorem Comparisons.surplus {covers : ℝ → Prop} (c : Comparisons ι covers) :
    ∃ score, covers score ∧ 2+b < score := by
  by_contra! h
  have hn : c.q.Near := ⟨h _ c.first,h _ c.second,h _ c.third⟩
  rcases le_or_gt c.q.H (1/2^32) with hh | hh
  · obtain ⟨t,hs,hl,hb⟩ := c.leaves hn hh
    rcases t.gain hn hh with hg | hg | ⟨j,hj,hg⟩
    · exact (h _ hs).not_gt hg
    · exact (h _ hl).not_gt hg
    · exact (h _ (hb j hj)).not_gt hg
  · obtain ⟨t,hs,hu⟩ := c.transport hn hh
    have low : t.Low := hs.map h
    obtain ⟨u,he,ho⟩ := hu low
    rcases low.gain hn hh u with hg | hg
    · exact (h _ he).not_gt hg
    · exact (h _ ho).not_gt hg

variable (X : Instance ι)

/-- Convert a comparison task height to units of capacity. -/
noncomputable def relative (i : ι) : ℝ := (X.height i : ℝ) / X.capacity

theorem finite_cutoff {s : Finset ι} {y : ι → ℝ} (hy : X.Fits s y) :
    ∃ k ∈ range trials, ∃ t : Finset ι, t ⊆ s ∧ X.Fits t y ∧
      (3-f)*(X.value s : ℝ) ≤ 3*(X.value t : ℝ) ∧
      (∀ i ∈ t, relative X i ≤ mu k ∨ 1-relative X i ≤ R k ∨
        (d k < relative X i ∧ relative X i ≤ 1-2*d k)) ∧
      t = retained s (relative X) k := by
  obtain ⟨k,hk,hp⟩ := good_cutoff s (relative X) (fun i => (X.profit i : ℝ))
    (fun i _ => Rat.cast_nonneg.mpr (X.profit_nonneg i))
  have sub : retained s (relative X) k ⊆ s := filter_subset _ _
  refine ⟨k,hk,_,sub,hy.restrict sub,?_,fun i hi => retained_class (mem_filter.mp hi).2,rfl⟩
  have hcast (u : Finset ι) : (X.value u : ℝ) = ∑ i ∈ u, (X.profit i : ℝ) := by
    classical
    unfold Instance.value
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih => rw [sum_insert hi,sum_insert hi,Rat.cast_add,ih]
  rw [hcast,hcast]
  exact hp

/-- An ideal score is covered if the corresponding algorithm attains it
up to a budget of `2^16 f` in the normalization of the retained packing. -/
def Covers (s : Finset ι) (xs : List (Answer ι)) (score : ℝ) : Prop :=
  ∃ a ∈ xs, (score - 2^16*f)*(X.value s : ℝ) ≤ 3*(X.value a.tasks : ℝ)

/-- Parameterized by the list of outputs for each cutoff, in any order. -/
def choose (outputs : ℕ → List (Answer ι)) : Answer ι :=
  X.best ((List.range trials).flatMap outputs)

variable {X} {outputs : ℕ → List (Answer ι)}

theorem choose_valid (h : ∀ k ∈ range trials, ∀ a ∈ outputs k, X.Valid a) :
    X.Valid (choose X outputs) := by
  apply X.best_valid
  intro a ha
  obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp ha
  exact h k (mem_range.mpr (List.mem_range.mp hk)) a hm

theorem choose_bound {s t : Finset ι} {k : ℕ}
    (ho : 0 < X.value s) (hk : k ∈ range trials)
    (ht : (3-f)*(X.value s : ℝ) ≤ 3*(X.value t : ℝ))
    (c : Comparisons ι (Covers X t (outputs k))) :
    target*(X.value s : ℝ) ≤ 3*(X.value (choose X outputs).tasks : ℝ) := by
  obtain ⟨score,⟨a,ha,hs⟩,hg⟩ := c.surplus
  have ha' : a ∈ (List.range trials).flatMap outputs :=
    List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (mem_range.mp hk),ha⟩
  have hv : (X.value a.tasks : ℝ) ≤ (X.value (choose X outputs).tasks : ℝ) :=
    Rat.cast_le.mpr (X.le_best ha')
  have hv' := hs.trans (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 3))
  exact le_of_not_gt (fun h => hg.not_ge (ideal_score_le (Rat.cast_pos.mpr ho) ht hv' h))

/-- The arithmetic reduction for the finite list. It remains to construct
the per-cutoff outputs in polynomial time and prove `valid` and `compare`
for those specific algorithms. -/
theorem approx_of_comparisons
    (valid : ∀ k ∈ range trials, ∀ a ∈ outputs k, X.Valid a)
    (compare : ∀ k ∈ range trials, ∀ t : Finset ι, X.Feasible t → 0 < X.value t →
      (∀ i ∈ t, relative X i ≤ mu k ∨ 1-relative X i ≤ R k ∨
        (d k < relative X i ∧ relative X i ≤ 1-2*d k)) →
      Nonempty (Comparisons ι (Covers X t (outputs k)))) :
    X.Approx (3/2 - 1/2^128) (choose X outputs).tasks (choose X outputs).addr := by
  refine ⟨choose_valid valid,?_⟩
  rintro s ⟨y,hy⟩
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_div,Rat.cast_one,Rat.cast_pow]
  simp only [Rat.cast_ofNat]
  change (X.value s : ℝ) ≤ ratio * _
  rcases (X.value_nonneg s).eq_or_lt with hz | ho
  · rw [← hz, Rat.cast_zero]
    exact mul_nonneg ratio_pos.le (Rat.cast_nonneg.mpr (X.value_nonneg _))
  obtain ⟨k,hk,t,_,ht,hp,classes,_⟩ := finite_cutoff X hy
  have htpos : 0 < X.value t := by
    apply (Rat.cast_pos (K := ℝ)).mp
    have hh := mul_pos (show 0 < 3-f by norm_num [f]) (Rat.cast_pos (K := ℝ) |>.mpr ho)
    linarith only [hh,hp]
  obtain ⟨c⟩ := compare k hk t ⟨y,ht⟩ htpos classes
  exact ratio_of_target (Rat.cast_nonneg.mpr ho.le) (choose_bound ho hk hp c)

end SAP.Quantitative
