/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadLocal

@[expose] public section

/-! Keep the cell charges in binary up to the final truncation by the quadratic budget. -/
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

theorem HasBook.total (h : HasBook e P) (hj : HasJob e (fun x => (P x).D) j)
    (hu : Bundled e P u) :
    Runs e (fun x => (↑((u x).jobs.sum (Broad.coupon (P x).D.X (j x))) : ℚ)) := by
  simp only [Nat.cast_sum]
  apply HasSet.sum hu.jobs
  exact floorNatRat (Jobs.item.height.div ((Runs.const 8).mul (h.meshSize hj).capture))

theorem HasBook.charge (h : HasBook e P) (hj : HasJob e (fun x => (P x).D) j)
    (hq : HasFour e Q) (hu : Bundled e P u) (hk : Runs e k) (v : Ω → ℚ) :
    Runs e (fun x => (↑(((P x).trial (v x) (j x)).charge (Q x) (u x) (k x)) : ℚ)) := by
  simp only [Trial.charge,Nat.cast_min,Nat.cast_add]
  exact (floorNatRat ((hq.snd.snd.fst.sub hq.snd.fst).div (h.meshSize hj))).min
    (hk.cast.add (h.total hj hu))

theorem HasBook.bounded (h : HasBook e P) (hk : Runs e (fun x => (k x : ℚ))) :
    Runs e (fun x => min (Broad.budget (P x).D.Label) (k x)) := by
  have hm : Runs e (fun x => (↑(min (Broad.budget (P x).D.Label) (k x)) : ℚ)) := by
    simp only [Nat.cast_min]
    exact h.budget.cast.min hk
  apply (hm.floor h.budget (fun x => Nat.cast_nonneg _)
    (fun x => by rw [Nat.floor_natCast];exact min_le_left _ _)).congr
  exact fun _ => Nat.floor_natCast _

theorem HasBook.joinEntries (h : HasBook e P) (hf : Listed e P f) (hg : Listed e P g)
    (v : Ω → ℚ) (j : ∀ x, (P x).D.Label) :
    Listed e P (fun x => ((P x).trial (v x) (j x)).join (f x) (g x)) :=
  (h.join hf.path hg.path).pair ((hf.stock.combine hg.stock h).pair
    (h.budget.minNat (hf.count.plus hg.count)))

theorem HasBook.combineEntries (h : HasBook e P)
    (hj : HasJob e (fun x => (P x).D) j) (hv : Runs e v) (hq : HasFour e Q)
    (ha : HasMark e P a) (hb : HasMark e P b) (hc : HasMark e P c) (hd : HasMark e P d)
    (hf : Listed e P f) (hg : Listed e P g) (hz : Listed e P z) :
    Listed e P (fun x => ((P x).trial (v x) (j x)).combine
      (Q x) (a x) (b x) (c x) (d x) (f x) (g x) (z x)) := by
  have hs := h.localStock hv hq ha hb hc hd j
  have hx := (hf.stock.combine (hg.stock.combine hz.stock h) h).combine hs h
  refine Runs.pair (h.join hf.path (h.join hg.path hz.path)) (Runs.pair hx ?_)
  apply h.bounded
  simp only [Nat.cast_add]
  exact (hf.count.cast.add (h.charge hj hq hs hg.count v)).add hz.count.cast

end SAP.Runtime.Low
