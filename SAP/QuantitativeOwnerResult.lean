/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerBottom

@[expose] public section

/-!
The extra pay of each trial is precisely the requested recovery term.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}

theorem obvious_result (L : Line Q.X) (hp : 0 < Q.X.value Q.P.s) :
    (obvious Q c L).result hp =
    Q.baseScore hp + wt Q.P (Q.selected c) - wt Q.P (Q.charged c) - wt Q.P (Q.border c)
      + tau * wt Q.P (Q.easy c) - 1/2^90 := by
  have he : (obvious Q c L).bonus = Q.X.value (Q.easy c)*(ε/7) :=
    (sum_mul _ _ _).symm
  rw [Trial.result,he]
  change Q.baseScore hp + wt Q.P (Q.selected c) - wt Q.P (Q.charged c) -
    wt Q.P (Q.border c) + _ - _ = _
  rw [show wt Q.P (Q.easy c) = 3*(Q.X.value (Q.easy c):ℝ)/(Q.X.value Q.P.s:ℝ) from rfl]
  unfold ε β tau
  push_cast
  ring

namespace Event
variable (E : Event Q c)
theorem bonus : E.trial.bonus = Q.X.value E.down * (795/1000) + Q.X.value E.up * (66/100) := by
  have hd : Disjoint E.down E.up := disjoint_left.mpr
    fun _ hi hj => (mem_filter.mp hj).2.2.2.2 (mem_filter.mp hi).2.2
  change (∑ i ∈ E.down ∪ E.up, Q.X.profit i * E.claim i) = _
  rw [sum_union hd,Instance.value,Instance.value,sum_mul,sum_mul]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun _ hi => congrArg (Q.X.profit _ * ·) (Fall.claim (mem_filter.mp hi).2))
    (sum_congr rfl fun _ hi => congrArg (Q.X.profit _ * ·) (Rise.claim (mem_filter.mp hi).2))

theorem result (hp : 0 < Q.X.value Q.P.s) :
    E.trial.result hp = Q.baseScore hp + wt Q.P E.kept - wt Q.P (Q.charged c) -
      wt Q.P (Q.border c) + (795/1000)*wt Q.P E.down + (66/100)*wt Q.P E.up - 1/2^90 := by
  rw [Trial.result,E.bonus]
  change Q.baseScore hp + wt Q.P E.kept - wt Q.P (Q.charged c) - wt Q.P (Q.border c) +
    _ - _ = _
  rw [show wt Q.P E.down = 3*(Q.X.value E.down:ℝ)/(Q.X.value Q.P.s:ℝ) from rfl,
    show wt Q.P E.up = 3*(Q.X.value E.up:ℝ)/(Q.X.value Q.P.s:ℝ) from rfl]
  push_cast
  ring
end Event

end
end SAP.Quantitative.Owner
