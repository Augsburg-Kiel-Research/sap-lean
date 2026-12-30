/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceMargin
public import SAP.CellsTinyRows

@[expose] public section

/-! A finite rational scale range. The period is fixed for a plan and
the number of periods is bounded by the binary lengths of the residuals. -/
namespace SAP.Quantitative.Price.Layer
open Cells Finset
open Tiny.Layer (room)

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m) (V : Plan)

def periods := 602 + (T.ids.map fun i => (Tiny.level (room X i)).natAbs).sum
def extent := V.L * periods T

theorem limits (i : ι) :
    601-(periods T : ℤ) ≤ Tiny.level (room X i) ∧
    Tiny.level (room X i)+1 ≤ (periods T : ℤ) := by
  have h : (Tiny.level (room X i)).natAbs ≤
      (T.ids.map fun j => (Tiny.level (room X j)).natAbs).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i,T.all i,rfl⟩)
  unfold periods
  omega

theorem upper : Tiny.pow2 (periods T) ≤ V.scale (extent T V) := by
  rw [Tiny.pow2,Plan.scale,zpow_natCast,zpow_natCast,extent,pow_mul]
  have h : (2:ℚ) ≤ 2^1024 :=
    (show (2:ℚ) = 2^1 by simp).le.trans (pow_le_pow_right₀ (by norm_num) (by decide))
  exact pow_le_pow_left₀ (by norm_num) (h.trans V.grow) _

theorem lower : K*V.scale (-(extent T V : ℤ)) ≤ Tiny.pow2 (601-(periods T:ℤ)) := by
  have hf : Tiny.pow2 (601-(periods T:ℤ)) = K*(Tiny.pow2 (periods T))⁻¹ := by
    rw [Tiny.pow2,zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0),div_eq_mul_inv]
    rfl
  rw [hf,Plan.scale,zpow_neg]
  apply mul_le_mul_of_nonneg_left _ kp.le
  simpa only [one_div,Plan.scale] using one_div_le_one_div_of_le (Tiny.positive _) (upper T V)

theorem has_index {i : ι} {k : ℤ} (h : V.scale k ≤ room X i)
    (h' : room X i ≤ K*V.scale k) :
    k ∈ Icc (-(extent T V:ℤ)) (extent T V:ℤ) := by
  obtain ⟨a,b⟩ := limits T i
  obtain ⟨l,u⟩ := Tiny.bracket ((V.positive k).trans_le h)
  rw [← Tiny.succ] at u
  refine mem_Icc.mpr ⟨V.strict.le_iff_le.mp ?_, V.strict.le_iff_le.mp ?_⟩
  · exact le_of_mul_le_mul_left ((lower T V).trans
      ((Tiny.mono.monotone a).trans (l.trans h'))) kp
  · exact h.trans (u.le.trans ((Tiny.mono.monotone b).trans (upper T V)))

end SAP.Quantitative.Price.Layer
