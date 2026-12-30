/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeFiltered

@[expose] public section

/-! # Generating the fixed-path game description -/
namespace SAP.Runtime
open Cells Policy Cells.Planner
set_option synthInstance.maxSize 1024

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}


variable {i : ∀ x, (D x).Label} {c : ∀ x, Fin (k x)}



theorem fixed_card {S J H : Type} (P : Book S J H) (p : ℚ) (s : P.σ) (f : P.α → P.α) :
    P.card (fixed p s f) =
      ((p,Coin.prob 0 true,Coin.prob 0 false),(P.key s,P.key s),
        (P.coords.map fun j => (P.ref j,(1 : ℚ)),P.coords.map fun j => (P.ref j,(1 : ℚ))),
        P.payload (fixed p s f)) := by
  simp [Book.card,Book.vector,Book.mult,fixed]

variable {q : ∀ x, Fin (k x) → RecordState}

theorem HasConfig.fixedAccept (h : HasConfig e D C) (hq : HasClocks e q)
    (hi : HasJob e D i) (hc : Runs e (fun x => (c x).val))
    (ok : ∀ x, (C x).allowed (i x) (c x)) :
    Runs e (fun x => ((D x).fixedBook (C x)).card
      ((C x).accept (q x) (i x) (c x))) := by
  have coin := h.coin hi hc ok
  have next := h.next hq hi hc ok
  have vector := h.vector hi hc ok
  exact (hi.profit.pair ((coin.prob true).pair (coin.prob false))).pair
    (((next true).pair (next false)).pair (((vector true).pair (vector false)).pair
      (hi.pair hc).single))

theorem HasConfig.fixedSkip (h : HasConfig e D C) {s : ∀ x, (C x).State}
    (hs : Runs e (fun x => clockKey (C x) (s x))) :
    Runs e (fun x => ((D x).fixedBook (C x)).card (fixed 0 (s x) id)) := by
  have v := h.data.ones h.cols
  apply ((Runs.const ((0:ℚ),Coin.prob 0 true,Coin.prob 0 false)).pair
    ((hs.pair hs).pair ((v.pair v).pair (.const ([] : Picks))))).congr
  intro x
  rw [fixed_card]
  rfl

theorem HasConfig.fixedChoices (h : HasConfig e D C) (hq : HasClocks e q)
    (hi : HasJob e D i) :
    Runs e (fun x => ((C x).choices (q x) (i x)).map ((D x).fixedBook (C x)).card) := by

  have hs : Runs e (fun x =>
      ((List.finRange (k x)).filter ((C x).allowed (i x))).map fun c =>
        ((D x).fixedBook (C x)).card ((C x).accept (q x) (i x) c)) := by
    apply h.cols.choices
    · intro Γ T _ p r k c hc
      exact (h.base p k).allowed (c := c) (hi.base (p := p) k) hc
    · intro Γ T _ p r k c hc ok
      exact (h.base p k).fixedAccept (c := c) (q := fun x => q (p x))
        (hq.base (p := p) k) (hi.base (p := p) k) hc ok
  exact hs.congr fun x => (List.map_map (f := (C x).accept (q x) (i x))
    (g := ((D x).fixedBook (C x)).card)
    (l := (List.finRange (k x)).filter ((C x).allowed (i x)))).symm

end SAP.Runtime
