/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeBook

@[expose] public section

/-! Evaluating path operations in any context with access to the survey. -/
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

namespace HasBook

theorem pull (h : HasBook e P) (f : Γ → Ω) {z : Γ → B}
    (hz : Runs z (fun y => e (f y))) : HasBook z (fun y => P (f y)) where
  data := h.data.base (p := f) hz
  states := h.states.base (p := f) hz
  limit := h.limit.comp (g := f) hz.size
  getOptions g _ hg := h.getOptions (f ∘ g) (hz.base (p := g) hg)
  getPay g _ hg := h.getPay (f ∘ g) (hz.base (p := g) hg)
  getJoin g _ hg := h.getJoin (f ∘ g) (hz.base (p := g) hg)
  getTest g _ hg := h.getTest (f ∘ g) (hz.base (p := g) hg)

theorem capture (h : HasBook e P) {I : Ω → Type} {v : ∀ x, List (I x)}
    {b : ∀ x, I x → B} :
    HasBook (read v e b) (fun u => P u.w) :=
  h.pull Cursor.w (Runs.input _).fst

theorem options (h : HasBook e P) (hl : Runs e l) (hr : Runs e r)
    (ha : HasMark e P a) (hb : HasMark e P b) :
    Scan e (fun x => (P x).survey.options (l x) (r x) (a x) (b x)) (fun x => (P x).path) :=
  h.getOptions id (Runs.input _) hl hr ha hb

theorem pay (h : HasBook e P) (hw : HasWord e P w) :
    Runs e (fun x => (P x).survey.pay (w x)) :=
  h.getPay id (Runs.input _) hw

theorem join (h : HasBook e P) (hv : HasWord e P v) (hw : HasWord e P w) :
    HasWord e P (fun x => (P x).survey.join (v x) (w x)) :=
  h.getJoin id (Runs.input _) hv hw

theorem test (h : HasBook e P) (hi : HasJob e (fun x => (P x).D) i) (hl : Runs e l)
    (ha : HasMark e P a) : Runs e (fun x => (P x).test (i x) (l x) (a x)) :=
  h.getTest id (Runs.input _) hi hl ha

theorem score (h : HasBook e P) (hp : HasPiece e P p) :
    Runs e (fun x => (P x).survey.score (P x).D.X (p x)) := by
  have hh : HasAnswer e (fun x => (P x).D) (fun x => (p x).jobs) := hp.snd
  exact (h.pay (w := fun x => (p x).route) hp.fst).add (hh.value h.data)

theorem fill (h : HasBook e P) (hp : HasPiece e P p) (hq : HasPiece e P q) :
    HasPiece e P (fun x => (P x).survey.fill (p x) (q x)) := by
  have hh : HasAnswer e (fun x => (P x).D) (fun x => (p x).jobs) := hp.snd
  have hk : HasAnswer e (fun x => (P x).D) (fun x => (q x).jobs) := hq.snd
  exact (h.join (v := fun x => (p x).route) (w := fun x => (q x).route) hp.fst hq.fst).pair
    (Low.join h.data hh hk)

end HasBook
end Low

end SAP.Runtime
