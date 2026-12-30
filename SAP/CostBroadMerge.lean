/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadCharge
public import SAP.CostBroadPool

@[expose] public section

/-! Concatenating two consecutive subpaths, with all possible intermediate states. -/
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

variable {xs ys zs : ∀ x, List (P x).Item}

theorem HasBook.joinSets (h : HasBook e P) (v : Ω → ℚ) (j : ∀ x, (P x).D.Label)
    (hx : Items e P xs) (hy : Items e P ys) :
    Items e P (fun x => (xs x).flatMap fun f => (ys x).map fun g =>
      ((P x).trial (v x) (j x)).join f g) := by
  let c := read xs e (fun x => (P x).item)
  have hc : HasBook c (fun u => P u.w) := h.capture
  have hh : Listed c (fun u => P u.w) (fun u => u.item) := Items.item
  have ht : Items c (fun u => P u.w) (fun u => ys u.w) := hy.capture
  apply Scan.bind hx
  apply Scan.mapTo ht
  exact hc.capture.joinEntries hh.capture Items.item _ _

theorem HasBook.twoPools (h : HasBook e P) (v : Ω → ℚ) (j : ∀ x, (P x).D.Label)
    (hp : Batch e P p) (hq : Batch e P q) (ha : HasMark e P a) (hc : HasMark e P c) :
    Items e P (fun x => (P x).survey.states.flatMap fun b =>
      (Trial.get (p x) (a x) b).flatMap fun f => (Trial.get (q x) b (c x)).map fun g =>
        ((P x).trial (v x) (j x)).join f g) := by
  let t := read (fun x => (P x).survey.states) e (fun x => (P x).key)
  have hb : HasMark t (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hx : Batch t (fun u => P u.w) (fun u => p u.w) := hp.capture
  have hy : Batch t (fun u => P u.w) (fun u => q u.w) := hq.capture
  apply h.states.bind
  exact h.capture.joinSets _ _ (hx.get ha.capture hb) (hy.get hb hc.capture)

theorem HasBook.mergePool (h : HasBook e P) (v : Ω → ℚ) (j : ∀ x, (P x).D.Label)
    (hp : Batch e P p) (hq : Batch e P q) :
    Batch e P (fun x => ((P x).trial (v x) (j x)).merge (p x) (q x)) := by
  apply h.pool
  have t := Runs.input (pairRead e P)
  exact h.capture.twoPools _ _ hp.capture hq.capture t.snd.fst t.snd.snd

end SAP.Runtime.Low
