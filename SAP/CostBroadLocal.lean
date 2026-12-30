/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadData

@[expose] public section

/-! Merging stocks and computing the local set on a cell of the grid. -/
namespace SAP.Runtime.Low
open Quantitative Quantitative.Trim Quantitative.Trim.Broad Finset
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {Ω Γ : Type 1} {R A S W : Type} [Code R] [Code A] [Code S] [Code W]
    {e : Ω → R} {P : Ω → Book S W}
    {a b c d : ∀ x, (P x).σ} {l r : Ω → ℚ} {G : Ω → Broad.Grid}
    {Q : Ω → Broad.Cell} {j i : ∀ x, (P x).D.Label}
    {v : Ω → ℚ} {k : Ω → ℕ} {n : Ω → ℤ}
    {u w : ∀ x, (P x).Bundle}
    {f g z : ∀ x, (P x).Item}
    {F : ∀ x, (P x).Pages} {p q t : ∀ x, (P x).Batch}

theorem Bundled.combine (h : Bundled e P u) (g : Bundled e P w) (hp : HasBook e P) :
    Bundled e P (fun x => (u x).join (w x)) := by
  let t := read (fun x => (P x).D.ids) e (fun x => (P x).D.job)
  have hj : HasJob t (fun y => (P y.w).D) (fun y => y.item) := HasJobs.item
  have hh : Bundled t (fun y => P y.w) (fun y => u y.w) := h.capture
  have hg : Bundled t (fun y => P y.w) (fun y => w y.w) := g.capture
  have test := hh.jobs.has hj
  refine Runs.pair (HasSet.union h.jobs g.jobs) (Runs.pair ?_ ?_)
  · apply hp.data.tab
    exact test.branch (hh.left.apply hj) (hg.left.apply hj)
  apply hp.data.tab
  exact test.branch (hh.right.apply hj) (hg.right.apply hj)

theorem HasBook.budget (h : HasBook e P) :
    Runs e (fun x => Broad.budget (P x).D.Label) :=
  (Runs.const 16).times (h.data.card.powN 2)

theorem HasBook.meshSize (h : HasBook e P) (hj : HasJob e (fun x => (P x).D) j) :
    Runs e (fun x => Broad.mesh (P x).D.X (j x)) :=
  hj.height.div ((Runs.const 128).mul h.data.card.cast)

theorem HasBook.localTest (h : HasBook e P) (hv : Runs e v) (hq : HasFour e Q)
    (ha : HasMark e P a) (hb : HasMark e P b) (hc : HasMark e P c) (hd : HasMark e P d)
    (hi : HasJob e (fun x => (P x).D) i) :
    Runs e (fun x => decide (v x * (P x).D.X.height (i x) ≤ (P x).D.X.profit (i x) ∧
      (Q x).s + (P x).D.X.height (i x) ≤ (Q x).t ∧
      (P x).test (i x) (Q x).s (b x) ∧ (P x).test (i x) (Q x).t (c x) ∧
      ¬ (P x).test (i x) (Q x).l (a x) ∧ ¬ (P x).test (i x) (Q x).r (d x))) := by
  apply ((hv.mul hi.height).le hi.profit).conj
  apply ((hq.snd.fst.add hi.height).le hq.snd.snd.fst).conj
  apply (h.test hi hq.snd.fst hb).conj
  apply (h.test hi hq.snd.snd.fst hc).conj
  exact (h.test hi hq.fst ha).compl.conj (h.test hi hq.snd.snd.snd hd).compl

theorem HasBook.localStock (h : HasBook e P) (hv : Runs e v) (hq : HasFour e Q)
    (ha : HasMark e P a) (hb : HasMark e P b) (hc : HasMark e P c) (hd : HasMark e P d)
    (j : ∀ x, (P x).D.Label) :
    Bundled e P (fun x => ((P x).trial (v x) (j x)).localJobs (Q x) (a x) (b x) (c x) (d x)) := by
  refine Runs.pair ?_ (Runs.pair ?_ ?_)
  · apply HasSet.filter (allJobs h.data)
    exact h.capture.localTest hv.capture hq.capture ha.capture hb.capture hc.capture hd.capture Jobs.item
  · apply h.data.tab
    exact hq.snd.fst.capture
  apply h.data.tab
  exact hq.snd.snd.fst.capture

end SAP.Runtime.Low
