/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadLocal
public import SAP.RuntimeTrimMerge

@[expose] public section

/-! Pools are indexed by two boundary states. Store just the first maximum for each pair and each retained charge. -/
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

variable {xs : ∀ x, List (P x).Item} {ps : ∀ x, List (P x).Batch}

omit [Code S] in
theorem Items.item :
    Listed (read xs e (fun x => (P x).item)) (fun u => P u.w) (fun u => u.item) :=
  Runs.item _ _ _

theorem Batch.get (h : Batch e P p) (ha : HasMark e P a) (hb : HasMark e P b) :
    Items e P (fun x => Trial.get (p x) (a x) (b x)) := by
  let c := read p e (fun x => (P x).line)
  have he := Runs.embEq (e := c) (fun u => (P u.w).pair)
    (v := fun u => u.item.1) (w := fun u => (a u.w,b u.w))
    (Runs.item _ _ _).fst (ha.pair hb).capture
  have ht := Scan.filter h (fun x z => decide (z.1 = (a x,b x))) he
  apply ht.mapTo
  exact (Runs.item _ _ _).snd

theorem HasBook.pool (h : HasBook e P) (v : Ω → ℚ) (j : ∀ x, (P x).D.Label)
    (m : ∀ x, (P x).σ → (P x).σ → List (P x).Item)
    (hm : Items (pairRead e P) (fun u => P u.w) (fun u => m u.w u.item.1 u.item.2)) :
    Batch e P (fun x => ((P x).trial (v x) (j x)).tab (m x)) := by
  apply (h.states.product h.states).bind
  apply Scan.mapTo hm
  exact (Runs.input (pairRead e P)).snd.capture.pair (Runs.item _ _ _)

theorem HasBook.blankPool (h : HasBook e P) (v : Ω → ℚ) (j : ∀ x, (P x).D.Label)
    (hl : Runs e l) (hr : Runs e r) :
    Batch e P (fun x => ((P x).trial (v x) (j x)).blank (l x) (r x)) := by
  have h0 := h.data.tab (fun _ _ => (0 : ℚ)) (.const 0)
  have hs : Bundled e P (fun _ => ⟨∅,fun _ => 0,fun _ => 0⟩) :=
    Runs.pair HasSet.empty (h0.pair h0)
  have t := Runs.input (pairRead e P)
  have hc := h.getOptions Cursor.w t.fst (a := fun u => u.item.1) (b := fun u => u.item.2)
    hl.capture hr.capture t.snd.fst t.snd.snd
  apply h.pool
  apply Scan.mapTo hc
  exact (Runs.item _ _ _).pair (hs.capture.capture.pair (.const 0))

theorem HasBook.perCharge (h : HasBook e P) (hs : Items e P xs) (hk : Runs e k) :
    Items e P (fun x => (((xs x).filter (fun f => decide (f.k = k x))).argmax
      (fun f => (P x).survey.pay f.x)).toList) := by
  apply Scan.maxList
  · exact Scan.filter hs _ (Items.item.count.equal hk.capture)
  exact h.capture.pay Items.item.path

theorem HasBook.chargeList (h : HasBook e P) (hs : Items e P xs) :
    Items e P (fun x => (List.range (Broad.budget (P x).D.Label + 1)).flatMap fun k =>
      (((xs x).filter (fun f => decide (f.k = k))).argmax
        (fun f => (P x).survey.pay f.x)).toList) := by
  apply (h.budget.plus (.const 1)).range.records.bind
  exact h.capture.perCharge hs.capture Runs.slot

theorem HasBook.compress (h : HasBook e P) (v : Ω → ℚ) (j : ∀ x, (P x).D.Label)
    (hs : Scan e ps (fun x => (P x).batch)) :
    Batch e P (fun x => ((P x).trial (v x) (j x)).compact (ps x)) := by
  have hh : Batch e P (fun x => (ps x).flatten) :=
    hs.join.congr fun x => by rw [List.map_flatten]; rfl
  apply h.pool
  let c := pairRead e P
  have hp : Batch c (fun u => P u.w) (fun u => (ps u.w).flatten) := hh.capture
  have t := Runs.input c
  exact h.capture.chargeList (hp.get t.snd.fst t.snd.snd)

end SAP.Runtime.Low
