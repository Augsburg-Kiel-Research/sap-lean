/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeChannels

@[expose] public section

/-! Compiling the reversed reading direction, marks and segment joins. -/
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
variable {C : ∀ x, Channel (D x).Label} {A : ∀ x, Trim.Scene (D x).Label}
    {d : Ω → Zone} {p q : Ω → ℚ}

namespace HasChannel

theorem states (_h : HasChannel e D C) (ht : HasTape e D P) :
    Scan e (fun x => ((C x).survey (P x)).states) (fun x => tip (D x)) := by
  apply ht.ends.congr
  intro x
  simp only [Channel.survey]
  split <;> rfl

theorem initial (h : HasChannel e D C) (ht : HasTape e D P) :
    HasTip e D (fun x => (C x).initial (P x)) := by
  apply ((h.reversed.equal (.const true)).branch (.const []) ht.start).congr
  intro x
  simp only [Channel.initial]
  split <;> rfl

theorem final (h : HasChannel e D C) (ht : HasTape e D P) :
    HasTip e D (fun x => (C x).final (P x)) := by
  apply ((h.reversed.equal (.const true)).branch ht.start (.const [])).congr
  intro x
  simp only [Channel.final]
  split <;> rfl

theorem options (h : HasChannel e D C) (ht : HasTape e D P)
    (hl : Runs e l) (hr : Runs e r) (ha : HasTip e D a) (hb : HasTip e D b) :
    Chains e D (fun x => ((C x).survey (P x)).options (l x) (r x) (a x) (b x)) := by
  apply ((h.reversed.equal (.const true)).branch (ht.extensions hr.neg hl.neg hb ha)
    (ht.extensions hl hr ha hb)).congr
  intro x
  simp only [Channel.survey]
  split <;> rfl

theorem pay (_h : HasChannel e D C) (ht : HasTape e D P) (hw : Tiles e D w) :
    Runs e (fun x => ((C x).survey (P x)).pay (w x)) := by
  apply (ht.pay hw).congr
  intro x
  simp only [Channel.survey]
  split <;> rfl

theorem join (h : HasChannel e D C) (P : ∀ x, Tape (Tile (D x).Label))
    {u : ∀ x, List (Tile (D x).Label)} (hu : Tiles e D u) (hw : Tiles e D w) :
    Tiles e D (fun x => ((C x).survey (P x)).join (u x) (w x)) := by
  apply ((h.reversed.equal (.const true)).branch (Scan.append hw hu) (Scan.append hu hw)).congr
  intro x
  simp only [Channel.survey]
  split <;> rfl

end HasChannel

theorem HasTape.span (ht : HasTape e D P) :
    Runs e (fun x => (P x).span) := by
  have hh := Scan.map ht.edges (fun x t => |(P x).limit t|) (by
    let c := read (fun x => (P x).edges) e (fun x => tile (D x))
    have hc : HasTape c (fun u => D u.w) (fun u => P u.w) := ht.capture
    have hl := hc.limit Tiles.item
    apply (hl.max hl.neg).congr
    intro x
    exact abs_eq_max_neg.symm)
  have he : Rationals e (fun x => ((P x).edges.map fun t => |(P x).limit t|).toFinset) :=
    Scan.toSet (a := fun _ => Function.Embedding.refl ℚ) hh.records
  exact (Rationals.maximum (HasSet.insert he (.const 0))
    (fun _ => insert_nonempty _ _)).add (.const 1)

end Low

end SAP.Runtime
