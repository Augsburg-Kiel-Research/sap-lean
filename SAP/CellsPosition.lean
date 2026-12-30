/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionFinish

@[expose] public section

/-!
# Algorithm for the position comparison

Each trial selects one common deformation for all groups. The algorithm
does not receive the comparison set or its addresses. Its scores cover
the full second row plus the visible explicit neighbors of the trial.
-/
namespace SAP.Quantitative.Cutoff
open Cells Finset Position Position.Layer
open Tiny.Layer (contained credit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (plans : List Plan)

def positionOutputs : List (Answer ι) :=
  let T := Board.clock X ids hn all
  let base := seed X k ids hn all T
  plans.flatMap fun A => (List.range n).map fun a => run T (radius X k) (radius_small X k) a A base

theorem position_length : (positionOutputs X k ids hn all plans).length = plans.length*n := by
  simp only [positionOutputs,List.length_flatMap,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat]

theorem seed_safe {m : ℕ} (T : Schedule X m) (a : ℕ) (A : Plan) (g : ℤ) :
    Sound T (radius X k) a A g (seed X k ids hn all T) := by
  intro l u _ _
  have hx : Gap.Inside X (univ.filter (contained T l u)) (side X k) (seed X k ids hn all T l u) :=
    inside_best X _ (Gap.valid (trial k X.cap_pos).1 ids hn all _)
  have hw : radius X k ≤ side X k := (residual_bounds X k ∅).1
  have hh := (guard_le A (radius X k) a g).trans hw
  refine ⟨hx.valid,fun _ hi => (mem_filter.mp (hx.sub hi)).2,?_⟩
  intro i hi
  exact ⟨hh.trans (hx.range i hi).1,(hx.range i hi).2.trans (sub_le_sub_left hh _)⟩

theorem position_valid (b : Answer ι) (hb : b ∈ positionOutputs X k ids hn all plans) : X.Valid b := by
  obtain ⟨A,_,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
  exact run_valid _ _ _ a A _ (seed_safe X k ids hn all _ a A)

omit [Fintype ι] in
theorem visible_bound (P : Classes ι) {U : Finset ι} {score : ℚ}
    (h : P.X.value P.H + (1-e)^2*(P.X.value P.M/2 + P.X.value P.I) +
      factor*((1-e)*P.X.value (P.S ∪ U)) ≤ score) (hd : Disjoint P.S U) :
    (1-8*e)*(P.rowB + P.X.value U) ≤ score := by
  have he : P.X.value (P.S ∪ U) = P.X.value P.S + P.X.value U := sum_union hd
  have h₀ : 0 ≤ e := by norm_num [e,n]
  have h₁ : 1-8*e ≤ (1-e)^2 := by norm_num [e,n]
  have h₂ : 1-8*e ≤ factor*(1-e) := by norm_num [factor,Position.mass,η,e,n]
  rw [← mul_assoc factor,he] at h
  unfold Classes.rowB
  linarith only [h,mul_nonneg h₀ (P.X.value_nonneg P.H),
    mul_le_mul_of_nonneg_right h₁ (P.X.value_nonneg P.M),
    mul_le_mul_of_nonneg_right h₁ (P.X.value_nonneg P.I),
    mul_le_mul_of_nonneg_right h₂ (P.X.value_nonneg P.S),
    mul_le_mul_of_nonneg_right h₂ (P.X.value_nonneg U)]

variable (s : Finset ι) (h : Retained X k s) {y : ι → ℝ} (hy : X.Fits s y)
    {D : ι → Bool} (hs : Sides (classes X k s) y D)
    {A : Plan} (ha : A ∈ plans) {U : Finset ι} (hv : ∀ i ∈ U, Visible A (classes X k s) y D i)

include h hy hs ha hv in
theorem position_solve :
    ∃ b ∈ positionOutputs X k ids hn all plans,
      (1-8*e)*((classes X k s).rowB + X.value U) ≤ X.value b.tasks := by
  let P := classes X k s
  let T := Board.clock X ids hn all
  let base := seed X k ids hn all T
  obtain ⟨a,ha',hk⟩ := Position.shift P (P.S ∪ U)
  obtain ⟨z,hz⟩ := Position.divide (P := P) hy
  let b := run T (radius X k) (radius_small X k) a A base
  have hc : credit T (payment P) 0 (Fintype.card ι) =
      (1-e)^2*(X.value P.M/2 + X.value P.I) := by
    have hu (t : Finset ι) : t.filter (contained T 0 (Fintype.card ι)) = t :=
      filter_true_of_mem fun i _ => ⟨Nat.zero_le _,T.ends i⟩
    rw [pay_interval,hu,hu]
  have hel : Eligible P (P.S ∪ U) A y D := fun i hi => (mem_union.mp hi).imp_right (hv i)
  have hd : Disjoint P.S U := disjoint_left.mpr fun i hi hj =>
    (mem_filter.mp hi).2 (mem_filter.mp (hv i hj).neighbor).2
  have hb := run_score (P := P) (T := T) (base := base) (w := payment P) hy (radius_small X k)
    rfl hz hs hel ha' (pay_open X k s hy) (seed_safe X k ids hn all _ a A)
    (fun l u _ _ => seed_score X k ids hn all T s h hy l u)
  refine ⟨b,List.mem_flatMap.mpr ⟨A,ha,List.mem_map.mpr
    ⟨a,List.mem_range.mpr (mem_range.mp ha'),rfl⟩⟩,visible_bound P ?_ hd⟩
  apply le_trans _ hb
  exact add_le_add (add_le_add_right hc.ge _) (mul_le_mul_of_nonneg_left hk
    (by norm_num [factor,Position.mass,η,e,n] : 0 ≤ factor))

noncomputable def share (X : Instance ι) (s U : Finset ι) :=
  3*(X.value U:ℝ)/(X.value s:ℝ)

include h hy hs ha hv in
theorem position_score (hp : 0 < X.value s) :
    Covers X s (positionOutputs X k ids hn all plans)
      (((classes X k s).mass hp).B + share X s U) := by
  obtain ⟨b,hb,he⟩ := position_solve X k ids hn all plans s h hy hs ha hv
  let P := classes X k s
  have hl : P.rowB + P.X.value U ≤ P.X.value P.s := by
    have hu := X.value_mono (show U ⊆ P.J from fun i hi => (hv i hi).neighbor)
    change P.X.value U ≤ P.X.value P.J at hu
    unfold Classes.rowB
    linarith only [P.parts,P.X.value_nonneg P.M,hu]
  have hf : (0:ℝ) ≤ f := by norm_num [f]
  have ht : (0:ℝ) < P.X.value P.s := Rat.cast_pos.mpr hp
  have hv' : (1-8*f)*((P.rowB:ℝ) + P.X.value U) ≤ P.X.value b.tasks := by
    rw [← cast_e]
    exact_mod_cast he
  refine ⟨b,hb,?_⟩
  change (((P.mass hp).B + share P.X P.s U) - 2^16*f)*(P.X.value P.s:ℝ) ≤ 3*(P.X.value b.tasks:ℝ)
  rw [share,sub_mul,add_mul,div_mul_cancel₀ _ ht.ne']
  have hl' := Rat.cast_le (K := ℝ) |>.mpr hl
  rw [Rat.cast_add] at hl'
  linarith only [score_B P hp,hv',mul_nonneg hf ht.le,mul_le_mul_of_nonneg_left hl' hf]

end SAP.Quantitative.Cutoff
