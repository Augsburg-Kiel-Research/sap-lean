/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerPlacement

@[expose] public section

/-!
The explicit solution satisfies every path and clearance condition of the sweep, with the extra query turned off.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Layout
variable (U : Layout Q c) {i j k A B : ι}

theorem split (hj : j ∈ U.G) (ha : A ∈ Q.H) (hm : Q.X.Meet j A) :
    U.fall j + Q.h j ≤ U.main A := by
  by_cases hp : Q.Pair A j
  · rw [U.main_major (Data.pair_major ha (U.floor_sub hj) hp)]
    linarith only [U.pair A ha j hj hp]
  exact (U.fall_top hj).trans (U.unpaired hj ha hm hp)

theorem stack (hj : j ∈ U.G) (hk : k ∈ U.G) (he : j ≠ k)
    (hm : Q.X.Meet j k) (hle : Q.h j ≤ Q.h k) : U.fall j + Q.h j ≤ U.fall k := by
  have hh := Data.separate (U.sub hj) (U.sub hk) he hm hle
  unfold ρ at hh
  refine (U.fall_top hj).trans ?_
  unfold edge
  linarith only [hh,U.fall_low hk,Q.X.pos j]

theorem floor_one (hj : j ∈ U.G) :
    0 ≤ U.fall j ∧ U.fall j + Q.h j ≤ Q.P.r ∧ U.fall j + Q.h j ≤ edge Q j := by
  have hh := (Data.propsF (U.floor_sub hj)).1
  obtain ⟨A,hA,hp,_⟩ := Data.u_witness hh
  exact ⟨(mul_nonneg U.pos.le (Data.ranges hh).2.2.1).trans (U.floor _ hj).1,
    (U.split hj hA hp.1).trans ((U.clearance hA).2.1.trans (Data.propsH hA).2.2.2),U.fall_top hj⟩

theorem feasible : U.scene.Feasible Q.X Q.P.r := by
  constructor
  · intro A hA
    have hh := U.clearance hA
    have hp := Data.propsH (Q := Q) hA
    exact ⟨(mul_nonneg U.pos.le hp.2.2.1.le).trans hh.1,hh.2.1,hp.2.2.2⟩
  · exact fun _ ha _ hb he hm => he (Data.unique (Q := Q) ha hb hm)
  · intro j hj
    have hh := (Data.propsF (U.floor_sub hj)).1
    obtain ⟨A,hA,hp,_⟩ := Data.u_witness hh
    have ht : j ∈ Q.P.rest := (mem_filter.mp (mem_filter.mp (Data.propsJ hh).2.1).1).1
    exact ⟨fun h => Classes.distinct ht (Data.propsH (Q := Q) h).1 rfl,A,hA,hp.1⟩
  · exact fun _ hj => U.floor_one hj
  · intro j hj k hk he hm
    rcases le_total (Q.h j) (Q.h k) with hh|hh
    · exact .inl (U.stack hj hk he hm hh)
    · exact .inr (U.stack hk hj he.symm (Q.X.meet_symm hm) hh)
  · exact fun _ hj _ ha hm => U.split hj ha hm

theorem physical : U.scene.Physical Q.X Q.P.r := by
  refine ⟨U.feasible,by norm_num [scene,κ],?_,?_,?_,?_,?_,?_⟩
  · intro A ha
    exact ⟨Data.v_nonneg U.floor_sub ha,Q.v_le U.G A,Q.v_witness U.G A⟩
  · intro j hj
    have hh := (Data.propsF (U.floor_sub hj)).1
    exact ⟨(Data.ranges hh).2.2.1,Data.u_witness hh⟩
  · intro A ha j hj hp
    have hh : Q.Pair A j := hp
    exact ⟨Data.v_at hj hh,Data.u_le ha hh.1⟩
  · intro A ha
    have h₀ := (Data.propsH (Q := Q) ha).2.2.1
    have h₁ := Data.v_nonneg U.floor_sub ha
    have h₂ : Q.v U.G A/2^154 ≤ Q.v U.G A/2^4 :=
      div_le_div_of_nonneg_left h₁ (by norm_num)
        (pow_le_pow_right₀ (by norm_num) (by decide))
    exact ⟨le_trans (h₂.trans (by linarith only [h₀,Q.v_le U.G A,mul_le_mul_of_nonneg_right U.scale.1 h₀.le]))
      (U.clearance ha).1,(U.clearance ha).2.2⟩
  · intro A ha
    exact ⟨div_le_self (Data.propsH (Q := Q) ha).2.2.1.le (by norm_num),le_rfl⟩
  intro j hj
  have hh := (Data.ranges (Data.propsF (U.floor_sub hj)).1).2.2.1
  have h₂ : Q.u j/2^154 ≤ Q.u j/2^4 := div_le_div_of_nonneg_left hh (by norm_num)
    (pow_le_pow_right₀ (by norm_num) (by decide))
  exact ⟨le_trans (h₂.trans (by linarith only [hh])) (U.fall_low hj),(U.floor _ hj).2,
    mul_le_mul_of_nonneg_right (by norm_num : (1:ℚ)+1/2^38 ≤ 2) (Q.X.pos j).le⟩

end Layout
end
end SAP.Quantitative.Owner
