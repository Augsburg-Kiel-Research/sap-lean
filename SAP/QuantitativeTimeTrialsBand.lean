/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTrialsLane
public import SAP.QuantitativeTimeTrialsChoose
public import SAP.CellsTimeBundleSolve

@[expose] public section

/-! Extracting the best marked trial from the fixed menu of lane alternatives. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 512
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {E : Ω → Type} [∀ x, DecidableEq (E x)] {a : ∀ x, E x ↪ A}
    {P : ∀ x, Slots.Trial (D x).Label (E x) (m x)} {n : Ω → ℤ}
    {u : ∀ x, Slots.Result (D x).Label (E x)}

open Rows.Bands Slots.Trial
variable [DecidableEq A]

theorem HasTrial.lanesTrial (h : HasTrial e D T a P) (hn : Runs e n)
    (hl : ∀ x, 0 ≤ lo (D x).X (n x)) (j : ℕ) :
    HasResult e D a (fun x => Slots.Trial.lanesTrial (T x) (P x) (hl x) j) := by
  let k := 2^j
  let l := fun x => lo (D x).X (n x)
  let w := fun x => size (n x) / (k:ℚ)
  have lh : Runs e l := h.times.data.capacity.sub hn.pow2
  have wh : Runs e w := (hn.pow2.div (.const 2)).div (.const (k:ℚ))
  let B := fun x => Low.lanes (D := D x) (T x) (a x) (P x) k (l x) (w x)
  let b := fun x => (strip (hl x) j).bounds (T x)
  let v := fun x => (B x).M.joint (B x).B (B x).bundles (b x) (1/32) (by norm_num) le_rfl
  have hg : HasBundleResult e B v := (h.lanes k lh wh).joint b _ _ _
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hc : HasSchedule c (fun u => D u.w) (fun u => T u.w) := h.times.capture
  have ha : HasTab c (fun u => (D u.w).expanded (T u.w))
      (fun u i => (B u.w).pick ((v u.w).bundle i)) := hg.bundle.capture
  let q := fun u : Cursor (fun x => (D x).ids) => Slots.back (v u.w).bundle u.item
  have hq : HasMaybe c (fun _ => tickKey k) q := ha.apply (hc.orig HasJobs.item)
  let r := read (fun u => (q u).toList) c (fun _ => ⇑(tickKey k))
  have hi : Runs r (fun u => u.item.val) := Runs.item _ _ _
  apply Runs.pair hg.marks
  apply h.times.data.tab
  apply (HasMaybe.elim hq (.const (false,(0:ℚ)))
    (fun u i => (true,position k (l u.w) (w u.w) i))
    ((Runs.const true).pair (lh.capture.capture.add (hi.cast.mul wh.capture.capture)))).congr
  intro u
  change (q u).elim _ _ = (decide (u.item ∈ assigned (Slots.back (v u.w).bundle)),
    (q u).elim 0 (position k (l u.w) (w u.w)))
  simp only [assigned_iff]
  dsimp only [q]
  cases Slots.back (v u.w).bundle u.item <;> simp

theorem HasTrial.band (h : HasTrial e D T a P) (hn : Runs e n)
    (hl : ∀ x, 0 ≤ lo (D x).X (n x)) :
    HasResult e D a (fun x => Slots.Trial.band (T x) (P x) (hl x)) :=
  h.choose (List.range 200) (f := fun x => Slots.Trial.lanesTrial (T x) (P x) (hl x))
    (h.tiny hn hl) (h.lanesTrial hn hl)

end Low

end SAP.Runtime
