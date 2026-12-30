/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTapeTable

@[expose] public section

/-! Recognizing boundary conditions and returning optimal extensions. -/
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

theorem boundary (h : HasTape e D P) (hl : Runs e l) (ha : HasTip e D a) :
    Runs e (fun x => decide ((P x).boundary (l x) (a x))) := by
  let c := read (fun x => (a x).toList) e (fun x => tile (D x))
  have hc : HasTape c (fun u => D u.w) (fun u => P u.w) := h.capture
  apply (Scan.forallMem ha (fun x i => l x < (P x).limit i)
    (hl.capture.lt (hc.limit Tiles.item))).congr
  intro x
  simp [Tape.boundary]

theorem extensions (h : HasTape e D P) (hl : Runs e l) (hr : Runs e r)
    (ha : HasTip e D a) (hb : HasTip e D b) :
    Chains e D (fun x => (P x).extensions (l x) (r x) (a x) (b x)) := by
  have hh := Scan.mem h.ends (fun x => (tip (D x)).injective) (i := b) hb
  have hm := (hl.le hr).conj ((h.boundary hl ha).conj ((h.boundary hr hb).conj hh))
  have hk := Chains.choices (h.table hr hb h.total) hb ha
  apply (hm.branch hk (.const [])).congr
  intro x
  simp [Tape.extensions]
  split <;> rfl

end HasTape
end Low

end SAP.Runtime
