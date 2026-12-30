/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OwnerWeights
public import SAP.OwnerInequalities

@[expose] public section

/-! Averaging applies first to the two owner events, then to the bin colors.
The algorithm has no access to the sampled coloring or orientation. -/
namespace SAP.Quantitative.Owner.Data
open Finset Price Tiny
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {A i j : ι}
    {t g : ℚ} {u : Finset ι}

open Lower (avg)
noncomputable section

variable [Fintype ι] (Q : Data ι) (L : Line Q.X) (hp : 0 < Q.X.value Q.P.s)

include L
theorem owner_mean (c : Paint)
    (bound : ∀ E : Event Q c, Q.baseScore hp + wt Q.P E.kept - wt Q.P (Q.charged c) -
      wt Q.P (Q.border c) + (795/1000) * wt Q.P ((Q.hard c).filter E.Fall) +
      (66/100) * wt Q.P ((Q.hard c).filter E.Rise) - 1/2^90 ≤ 2+Quantitative.b) :
    Q.baseScore hp + (98/100) * wt Q.P (Q.selected c) - wt Q.P (Q.charged c) -
      wt Q.P (Q.border c) + recoveryRate * wt Q.P (Q.hard c) - 1/2^90 ≤ 2+Quantitative.b := by
  have hh := Saturation.Sample.mono fun x => bound (Q.experiment L c x)
  simp only [Saturation.Sample.sub,Saturation.Sample.add,Saturation.Sample.mul,avg.const] at hh
  unfold recoveryRate
  linarith only [hh,Q.kept_avg L c hp,Q.fall_avg L c hp,Q.rise_avg L c hp]

theorem finish (ready : Q.Ready hp) (hh : 1/2^32 < (Q.P.mass hp).H)
    (easy : ∀ c : Paint, Q.baseScore hp + wt Q.P (Q.selected c) - wt Q.P (Q.charged c) -
      wt Q.P (Q.border c) + tau * wt Q.P (Q.easy c) - 1/2^90 ≤ 2+Quantitative.b)
    (owner : ∀ c : Paint, ∀ E : Event Q c, Q.baseScore hp + wt Q.P E.kept -
      wt Q.P (Q.charged c) - wt Q.P (Q.border c) +
      (795/1000) * wt Q.P ((Q.hard c).filter E.Fall) +
      (66/100) * wt Q.P ((Q.hard c).filter E.Rise) - 1/2^90 ≤ 2+Quantitative.b) : False := by
  obtain ⟨a,ha,hs⟩ := Q.shift hp
  obtain ⟨hx,hl,hu,hb⟩ := ready
  have he := Saturation.Sample.mono fun f => easy (Q.draw ha f)
  have ho := Saturation.Sample.mono fun f => Q.owner_mean L hp (Q.draw ha f) (owner _)
  simp only [Saturation.Sample.sub,Saturation.Sample.add,Saturation.Sample.mul,avg.const,
    Q.charged_avg hp ha] at he ho
  exact (Q.recovery ha L hp hs (Q.P.mass hp).H (Q.baseScore hp)).final_contradiction hh hx hl hu hb he ho

end
end SAP.Quantitative.Owner.Data
