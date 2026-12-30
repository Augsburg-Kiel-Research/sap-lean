/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeBookAccess

@[expose] public section

/-! Joining a candidate plan to its two optimal outer extensions. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R S W B : Type} [Code R] [Code S] [Code W] [Code B]
    {e : Ω → R} {P : Ω → Book S W}
    {a b : ∀ x, (P x).σ} {l r : Ω → ℚ}
    {i : ∀ x, (P x).D.Label} {v w : ∀ x, (P x).W}
    {p q : ∀ x, (P x).Piece}

variable {u : Ω → ℚ}

abbrev HasBlock (e : Ω → R) (P : Ω → Book S W)
    (f : ∀ x, Trim.Block (P x).D.Label (P x).σ (P x).W) :=
  ∀ {Γ : Type 1} {A : Type} [Code A] (g : Γ → Ω) {z : Γ → A},
    Runs z (fun y => e (g y)) → ∀ {a b : ∀ y, (P (g y)).σ},
      HasMark z (fun y => P (g y)) a → HasMark z (fun y => P (g y)) b →
      HasPieces z (fun y => P (g y)) (fun y => f (g y) (a y) (b y))

theorem HasBook.surround (h : HasBook e P) (hl : Runs e l) (hu : Runs e u) (hr : Runs e r)
    (ha : HasMark e P a) (hb : HasMark e P b)
    {f : ∀ x, Trim.Block (P x).D.Label (P x).σ (P x).W} (hf : HasBlock e P f) :
    HasPieces e P (fun x => (P x).survey.surround (l x) (u x) (r x) (a x) (b x) (f x)) := by
  let L := fun x => (P x).survey.states
  let c := read L e (fun x => ⇑(P x).key)
  have hc : HasBook c (fun y => P y.w) := h.capture
  have hi : HasMark c (fun y => P y.w) (fun y => y.item) := Runs.item _ _ _
  have hx := hc.options hl.capture (.const 0) (a := fun y => a y.w) ha.capture hi
  let d := read (fun y : Cursor L => L y.w) c (fun y => ⇑(P y.w).key)
  have hd : HasBook d (fun y => P y.w.w) := hc.capture
  have hj : HasMark d (fun y => P y.w.w) (fun y => y.item) := Runs.item _ _ _
  have hk : HasMark d (fun y => P y.w.w) (fun y => y.w.item) := hi.capture
  have hz := hd.options hu.capture.capture hr.capture.capture hj
    (b := fun y => b y.w.w) hb.capture.capture
  have hg := hf (Cursor.w ∘ Cursor.w) (Runs.input d).fst.fst hk hj
  let M := fun y : Cursor (fun y : Cursor L => L y.w) =>
    (P y.w.w).survey.options (l y.w.w) 0 (a y.w.w) y.w.item
  let N := fun y : Cursor M => (P y.w.w.w).survey.options (u y.w.w.w)
    (r y.w.w.w) y.w.item (b y.w.w.w)
  let V := fun y : Cursor N => f y.w.w.w.w y.w.w.w.item y.w.w.item

  let C := read M d (fun y => (P y.w.w).path)
  let Z := read N C (fun y => (P y.w.w.w).path)
  let H := read V Z (fun y => (P y.w.w.w.w).piece)
  let Q := fun y : Cursor V => P y.w.w.w.w.w
  have hh : HasBook H Q := hd.capture.capture.capture
  have hy : HasWord H Q (fun y => y.w.w.item) := (Runs.input H).fst.fst.snd
  have hq : HasWord H Q (fun y => y.w.item) := (Runs.input H).fst.snd
  have hv : HasWord H Q (fun y => y.item.route) := (Runs.input H).snd.fst
  unfold Survey.surround
  apply Scan.bind h.states
  apply Scan.bind hc.states
  apply Scan.bind hx.capture
  apply Scan.bind hz.capture
  apply Scan.mapTo hg.capture.capture
  exact (hh.join hy (hh.join hv hq)).pair (Runs.input H).snd.snd

end Low

end SAP.Runtime
