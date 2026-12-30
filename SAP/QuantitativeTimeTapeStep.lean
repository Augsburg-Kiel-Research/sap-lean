/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTape

@[expose] public section

/-! One round of maximizing tape extensions for every starting edge. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R B : Type} [Code R] [Code B]
    {e : Ω → R} {D : Ω → Source} {P : ∀ x, Tape (Tile (D x).Label)}
    {s : ∀ x, Finset (D x).Label} {a b : ∀ x, Option (Tile (D x).Label)}
    {i j : ∀ x, Tile (D x).Label} {t : ∀ x, Time.State (D x).Label}
    {l r : Ω → ℚ} {w : ∀ x, List (Tile (D x).Label)}
    {v : ∀ x, List (List (Tile (D x).Label))}

namespace HasTape

theorem raw (h : HasTape e D P) (hr : Runs e r) (hb : HasTip e D b) (hv : Chains e D v) :
    Chains e D (fun x => (P x).raw (r x) (b x) (v x)) := by
  let L := fun x => (P x).edges.filter (fun i => decide ((P x).limit i ≤ r x))
  have hl : Tiles e D L := Scan.filter h.edges _ ((h.capture.limit Tiles.item).le hr.capture)
  let c := read L e (fun x => tile (D x))
  have hc : HasTape c (fun u => D u.w) (fun u => P u.w) := h.capture
  have hi : HasTile c (fun u => D u.w) (fun u => u.item) := Tiles.item
  have hh : HasTip c (fun u => D u.w) (fun u => b u.w) := hb.capture
  have hg : Chains c (fun u => D u.w) (fun u => v u.w) := hv.capture
  let d := read (fun u : Cursor L => v u.w) c (fun u => chainCode (D u.w))
  have hd : HasTape d (fun u => D u.w.w) (fun u => P u.w.w) := hc.capture
  have hj : HasTile d (fun u => D u.w.w) (fun u => u.w.item) := hi.capture
  have hm : HasTip d (fun u => D u.w.w) (fun u => b u.w.w) := hh.capture
  have ht := Scan.filter hg (fun u w => (P u.w).next u.item (Tape.state (b u.w) w))
    (hd.next hj (Tiles.state Chains.item hm))
  refine Scan.cons (Scan.bind hl _ _ ?_) (.const [])
  exact Scan.mapTo ht _ _ (hi.capture.cons (Runs.item _ _ _))

theorem step (h : HasTape e D P) (hr : Runs e r) (hb : HasTip e D b)
    {k : Ω → ℕ} (hv : Chains e D (fun x => (P x).table (r x) (b x) (k x))) :
    Chains e D (fun x => (P x).table (r x) (b x) (k x + 1)) := by
  let ys := fun x => (P x).raw (r x) (b x) ((P x).table (r x) (b x) (k x))
  let c := read (fun x => (P x).ends) e (fun x => ⇑(tip (D x)))
  have hc : HasTape c (fun u => D u.w) (fun u => P u.w) := h.capture
  have ha : HasTip c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have hh : HasTip c (fun u => D u.w) (fun u => b u.w) := hb.capture
  have hg : Chains c (fun u => D u.w) (fun u => ys u.w) := (h.raw hr hb hv).capture
  have ht := Chains.choices hg hh ha
  have he := Scan.maxRecord ht (fun u => (P u.w).pay) (hc.capture.pay Chains.item)
  simp only [Tape.table]
  apply Scan.options h.ends
  apply ((he.equal (.const none)).branch (.const []) (he.getD (.const [])).single).congr
  intro u
  dsimp only [ys]
  cases (Tape.choices (b u.w) ((P u.w).raw (r u.w) (b u.w)
    ((P u.w).table (r u.w) (b u.w) (k u.w))) u.item).argmax (P u.w).pay <;> rfl

end HasTape
end Low

end SAP.Runtime
