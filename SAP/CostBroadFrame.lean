/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadMerge

@[expose] public section

/-! Tabulating the four boundaries of a grid cell and all three intervening entries. -/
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

theorem HasBook.triplet (h : HasBook e P) (hj : HasJob e (fun x => (P x).D) j)
    (hv : Runs e v) (hq : HasFour e Q)
    (ha : HasMark e P a) (hb : HasMark e P b) (hc : HasMark e P c) (hd : HasMark e P d)
    (hf : Listed e P f) (hy : Items e P ys) (hz : Items e P zs) :
    Items e P (fun x => (ys x).flatMap fun g => (zs x).map fun z =>
      ((P x).trial (v x) (j x)).combine (Q x) (a x) (b x) (c x) (d x) (f x) g z) := by
  let t := read ys e (fun x => (P x).item)
  have ht : HasBook t (fun u => P u.w) := h.capture
  have hg : Listed t (fun u => P u.w) (fun u => u.item) := Items.item
  have hk : Items t (fun u => P u.w) (fun u => zs u.w) := hz.capture
  apply Scan.bind hy
  apply Scan.mapTo hk
  exact ht.capture.combineEntries hj.capture.capture hv.capture.capture hq.capture.capture
    ha.capture.capture hb.capture.capture hc.capture.capture hd.capture.capture
    hf.capture.capture hg.capture Items.item

theorem HasBook.threeItems (h : HasBook e P) (hj : HasJob e (fun x => (P x).D) j)
    (hv : Runs e v) (hq : HasFour e Q)
    (ha : HasMark e P a) (hb : HasMark e P b) (hc : HasMark e P c) (hd : HasMark e P d)
    (hx : Items e P xs) (hy : Items e P ys) (hz : Items e P zs) :
    Items e P (fun x => (xs x).flatMap fun f => (ys x).flatMap fun g => (zs x).map fun z =>
      ((P x).trial (v x) (j x)).combine (Q x) (a x) (b x) (c x) (d x) f g z) := by
  apply Scan.bind hx
  exact h.capture.triplet hj.capture hv.capture hq.capture ha.capture hb.capture hc.capture
    hd.capture Items.item hy.capture hz.capture

theorem HasBook.middle (h : HasBook e P) (hj : HasJob e (fun x => (P x).D) j)
    (hv : Runs e v) (he : HasFour e Q)
    (ha : HasMark e P a) (hb : HasMark e P b) (hd : HasMark e P d)
    (hp : Batch e P p) (hq : Batch e P q) (ht : Batch e P t) :
    Items e P (fun x => (P x).survey.states.flatMap fun c =>
      (Trial.get (p x) (a x) (b x)).flatMap fun f => (Trial.get (q x) (b x) c).flatMap fun g =>
        (Trial.get (t x) c (d x)).map fun z =>
          ((P x).trial (v x) (j x)).combine (Q x) (a x) (b x) c (d x) f g z) := by
  let m := read (fun x => (P x).survey.states) e (fun x => (P x).key)
  have hc : HasMark m (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hx : Batch m (fun u => P u.w) (fun u => q u.w) := hq.capture
  have hy : Batch m (fun u => P u.w) (fun u => t u.w) := ht.capture
  apply h.states.bind
  exact h.capture.threeItems hj.capture hv.capture he.capture ha.capture hb.capture hc hd.capture
    (hp.get ha hb).capture (hx.get hb.capture hc) (hy.get hc hd.capture)

theorem HasBook.framePool (h : HasBook e P) (hj : HasJob e (fun x => (P x).D) j)
    (hv : Runs e v) (he : HasFour e Q)
    (hp : Batch e P p) (hq : Batch e P q) (ht : Batch e P t) :
    Batch e P (fun x => ((P x).trial (v x) (j x)).frame (Q x) (p x) (q x) (t x)) := by
  apply h.pool
  have ti := Runs.input (pairRead e P)
  have hc : HasBook (pairRead e P) (fun u => P u.w) := h.capture
  apply hc.states.bind
  exact hc.capture.middle hj.capture.capture hv.capture.capture he.capture.capture
    ti.snd.fst.capture (Runs.item _ _ _) ti.snd.snd.capture
    hp.capture.capture hq.capture.capture ht.capture.capture

end SAP.Runtime.Low
