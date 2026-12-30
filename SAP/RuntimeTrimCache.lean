/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimPlan

@[expose] public section

/-! # Reading and updating all subintervals by their cut coordinates -/
namespace SAP.Runtime
open Quantitative Quantitative.Trim
open scoped Low
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

namespace Low
variable {Ω Γ : Type 1} {R S W B : Type} [Code R] [Code S] [Code W] [Code B]
    {e : Ω → R} {P : Ω → Book S W}
    {a b : ∀ x, (P x).σ} {l r : Ω → ℚ}
    {i : ∀ x, (P x).D.Label} {v w : ∀ x, (P x).W}
    {p q : ∀ x, (P x).Piece} {M N : ∀ x, (P x).Matrix}
    {V : Ω → Finset ℚ} {n : Ω → ℤ} {roof : Ω → ℚ}


variable {k : Ω → ℕ}
open Trim.Matrix
theorem HasBook.cacheZero (h : HasBook e P) (hr : Runs e roof) (hn : Runs e n)
    (hv : Rationals e V) : HasCache e P roof n V (fun _ => 0) := by
  apply (h.cutList hr hn hv).select
  exact Runs.slot.pair (h.capture.gap hn.low.capture Runs.slot)

theorem HasBook.cacheRow (h : HasBook e P) (hr : Runs e roof) (hn : Runs e n)
    (hv : Rationals e V) (hk : HasCache e P roof n V k) (hu : Runs e r) :
    HasMatrix e P (fun x => ((P x).plan (roof x) (n x) (V x)).table (k x + 1) (r x)) := by
  let G := fun x => (P x).plan (roof x) (n x) (V x)
  let xs := fun x => (G x).names.filter ((G x).eligible (r x))
  let c := read xs e (fun x t => ((P x).D.job t.1,t.2))
  have hc : HasBook c (fun u => P u.w) := h.capture
  have hi : HasJob c (fun u => (P u.w).D) (fun u => u.item.1) := (Runs.item _ _ _).fst
  have hw : Runs c (fun u => u.item.2) := (Runs.item _ _ _).snd
  have hp : HasCache c (fun u => P u.w) (fun u => roof u.w) (fun u => n u.w)
      (fun u => V u.w) (fun u => k u.w) := hk.capture
  have hm := hp.read (hw.sub hi.height) fun u => List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨_,(List.mem_filter.mp u.mem).1,rfl⟩)
  have ht := hc.unit hr.capture hi hw hu.capture
  have hd : HasMatrices e P (fun x => (xs x).map ((G x).add ((G x).table (k x)) (r x))) :=
    (h.eligible hr hn hv hu).mapTo _ _ (hc.merge hm ht)
  simp only [Narrow.Plan.unfold_table]
  exact h.best (Scan.cons hd (h.gap hn.low hu))

theorem HasBook.cacheStep (h : HasBook e P) (hr : Runs e roof) (hn : Runs e n)
    (hv : Rationals e V) (hk : HasCache e P roof n V k) :
    HasCache e P roof n V (fun x => k x + 1) := by
  apply (h.cutList hr hn hv).select
  exact Runs.slot.pair (h.capture.cacheRow hr.capture hn.capture hv.capture hk.capture Runs.slot)

end Low
end SAP.Runtime
