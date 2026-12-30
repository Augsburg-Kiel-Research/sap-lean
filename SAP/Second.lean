/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TinyIntegral

@[expose] public section

/-! Second row of the comparison table, including an actual packing
witness preserving all the chosen tall and gap tasks. The selection of
the tall path and recursive optimization across groups are separate. -/
namespace SAP.Quantitative.Cutoff
open Finset
variable {ι : Type} (P : Classes ι)

theorem second_bound {central extras score : ℚ}
    (hc : (1-e)^2*(P.X.value P.M/2 + P.X.value P.I) ≤ central)
    (ht : (1-e)*P.X.value P.S ≤ extras)
    (hv : P.X.value P.H + central + (1-11*η)*(Tiny.mass*extras) ≤ score) :
    (1-6*e)*P.rowB ≤ score := by
  have he : 0 ≤ e := by norm_num [e,n]
  have h₁ : 1-6*e ≤ (1-e)^2 := by norm_num [e,n]
  have h₂ : 1-6*e ≤ (1-11*η)*Tiny.mass*(1-e) := by norm_num [Tiny.mass,η,e,n]
  have h₃ : 0 ≤ (1-11*η)*Tiny.mass := by norm_num [Tiny.mass,η,e,n]
  unfold Classes.rowB
  linarith only [hc,hv,mul_le_mul_of_nonneg_left ht h₃,
    mul_nonneg he (P.X.value_nonneg P.H),mul_le_mul_of_nonneg_right h₁ (P.X.value_nonneg P.M),
    mul_le_mul_of_nonneg_right h₁ (P.X.value_nonneg P.I),
    mul_le_mul_of_nonneg_right h₂ (P.X.value_nonneg P.S)]

variable [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ) (s : Finset ι)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)

theorem second_exists (h : Retained X k s) (hs : X.Feasible s) :
    let Q := classes X k s
    ∃ b ∈ gapAnswers X k ids hn all Q.H, ∃ c : Answer ι,
      X.Valid c ∧ Q.H ∪ b.tasks ⊆ c.tasks ∧ (1-6*e)*Q.rowB ≤ X.value c.tasks := by
  let Q := classes X k s
  obtain ⟨y,hy⟩ := hs
  obtain ⟨hw,_,hl⟩ := residual_bounds X k s
  have hr : 2*Q.r < Q.X.capacity := by
    change 2*(classes X k s).r < X.capacity
    linarith
  obtain ⟨a,ha,hk⟩ := Tiny.shift Q
  obtain ⟨z,hz⟩ := Tiny.divide (P := Q) hy
  obtain ⟨b,hb,hc⟩ := gap_score X k s ids hn all h hy
  have hb' := Gap.valid (trial k X.cap_pos).1 ids hn all (Gap.clear X Q.H univ) b hb
  obtain ⟨c,hc',sub,hv⟩ := Tiny.integral hy hr rfl hz ha hb' hw
  refine ⟨b,hb,c,hc',sub,second_bound Q hc hk (le_trans ?_ hv)⟩
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (by linarith [(trial k X.cap_pos).1.positive])
    (mul_nonneg Tiny.mass_pos.le (X.value_nonneg _))

end SAP.Quantitative.Cutoff
