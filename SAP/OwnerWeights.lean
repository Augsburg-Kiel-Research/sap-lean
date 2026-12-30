/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OwnerExperiment

@[expose] public section

/-! Retention and request probabilities, with a shared orientation for all tasks. -/
namespace SAP.Quantitative.Owner.Data
open Finset Price Tiny
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {A i j : ι}
    {t g : ℚ} {u : Finset ι}

open Lower (avg)
open Saturation.Sample (ind)
noncomputable section

variable [Fintype ι] (Q : Data ι) (L : Line Q.X) (c : Paint)
    (hp : 0 < Q.X.value Q.P.s)
include hp in
theorem kept_avg :
    98/100 * wt Q.P (Q.selected c) ≤ avg fun x => wt Q.P (Q.experiment L c x).kept := by
  apply Saturation.Sample.lower Q.P hp (U := Q.selected c)
    (fun x j => ¬(Q.experiment L c x).mark (Q.owner (Q.experiment L c x).L j))
  intro j _
  rw [draw_avg]
  simp only [experiment,survives_avg]
  norm_num

include hp in
theorem fall_avg :
    2/100 * wt Q.P (Q.hard c) ≤
      avg fun x => wt Q.P ((Q.hard c).filter (Q.experiment L c x).Fall) := by
  apply Saturation.Sample.lower Q.P hp (U := Q.hard c)
    (fun x => (Q.experiment L c x).Fall)
  intro j hj
  rw [draw_avg]
  simp only [Event.Fall,hj,true_and,experiment,marked_avg]
  norm_num

def riseProb (i : ι) := avg fun f : ι → Fin 50 =>
  ind ((Event.mk L (fun k => f k = 0) : Event Q c).Rise i)

theorem oriented_avg (hi : i ∈ Q.hard c)
    (h : Q.Order (Q.selected c) L i (Q.origin c i) (Q.wall c i)) :
    Q.riseProb L c i = 2/100*(98/100) := by
  unfold riseProb
  simp only [Event.Rise,hi,h,true_and]
  exact both_avg (h.different (hard_case hi).small)

theorem rise_nonneg : 0 ≤ Q.riseProb L c i :=
  (avg.const 0).symm.le.trans (Saturation.Sample.mono fun _ => Saturation.Sample.pos _)

include hp in
theorem rise_avg :
    1/2*(2/100)*(98/100) * wt Q.P (Q.hard c) ≤
      avg fun x => wt Q.P ((Q.hard c).filter (Q.experiment L c x).Rise) := by
  apply Saturation.Sample.lower Q.P hp (U := Q.hard c)
    (fun x => (Q.experiment L c x).Rise)
  intro j hj
  rw [draw_avg]
  change _ ≤ (Q.riseProb L c j + Q.riseProb L.rev c j) / 2
  rcases (hard_case hj).order L with h|h
  · rw [Q.oriented_avg L c hj h]
    linarith only [Q.rise_nonneg (i := j) L.rev c]
  · rw [Q.oriented_avg L.rev c hj h]
    linarith only [Q.rise_nonneg (i := j) L c]

end
end SAP.Quantitative.Owner.Data
