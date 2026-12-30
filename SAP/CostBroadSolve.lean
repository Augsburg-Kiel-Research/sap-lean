/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadTime
public import SAP.CostBroadProject

@[expose] public section

/-! The wide-slab solver loops over the two input identifiers, then returns all the resulting pieces in the prescribed order. -/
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

variable {roof : Ω → ℚ} {V : Ω → Finset ℚ}

theorem HasBook.oneWide (h : HasBook e P) (hr : Runs e roof) (hn : Runs e n)
    (hv : Rationals e V) (ha : HasMark e P a) (hb : HasMark e P b)
    (hi : HasJob e (fun x => (P x).D) i) (hj : HasJob e (fun x => (P x).D) j) :
    HasPieces e P (fun x => (Trial.get ((Broad.attempt (P x).survey (P x).D.X
      (P x).test (roof x) (n x) (b x) (Trim.price (P x).D.X (i x)) (j x)).run
        (Broad.grid (roof x) (n x) (V x))) (a x) (b x)).map (Broad.output (P x).D.X)) := by
  let C := fun x => (P x).clamp (roof x) (Trim.Matrix.low (n x))
    (Trim.Matrix.high (roof x) (n x)) (b x)
  have hc : HasBook e C := h.clamp hr hn.low (hr.high hn) hb
  have hh := hc.runWide (P := C) (broadGrid hr hn hv) (j := j) hi.price hj
  have hs := hh.get (P := C) (a := a) (b := b) ha hb
  apply Scan.mapTo hs
  exact Listed.output Items.item h.capture

theorem HasBook.widePieces (h : HasBook e P) (hr : Runs e roof) (hn : Runs e n)
    (hv : Rationals e V) (ha : HasMark e P a) (hb : HasMark e P b) :
    HasPieces e P (fun x =>
      let ids := (univ : Finset (P x).D.Label).sort (· ≤ ·)
      ids.flatMap fun i => ids.flatMap fun j =>
        (Trial.get ((Broad.attempt (P x).survey (P x).D.X
          (P x).test (roof x) (n x) (b x) (Trim.price (P x).D.X i) j).run
          (Broad.grid (roof x) (n x) (V x))) (a x) (b x)).map (Broad.output (P x).D.X)) := by
  let L := fun x => (univ : Finset (P x).D.Label).sort (· ≤ ·)
  let t := read L e (fun x => (P x).D.job)
  have hc : HasBook t (fun u => P u.w) := h.capture
  have hi : HasJob t (fun u => (P u.w).D) (fun u => u.item) := HasJobs.item
  have hs : HasJobs e (fun x => (P x).D) L := (allJobs h.data).sorted
  have ht : HasJobs t (fun u => (P u.w).D) (fun u => L u.w) := hs.capture
  apply Scan.bind hs
  apply Scan.bind ht
  exact hc.capture.oneWide hr.capture.capture hn.capture.capture hv.capture.capture
    ha.capture.capture hb.capture.capture hi.capture HasJobs.item

theorem HasBook.broad (h : HasBook e P) (hr : Runs e roof) (hn : Runs e n)
    (hv : Rationals e V) :
    HasMatrix e P (fun x => Broad.solve (P x).survey (P x).D.X (P x).test
      (roof x) (n x) (V x)) := by
  apply Scan.append (h.gap hn.low (hr.high hn))
  apply h.tabulate
  have t := Runs.input (pairRead e P)
  exact h.capture.widePieces hr.capture hn.capture hv.capture t.snd.fst t.snd.snd

end SAP.Runtime.Low
