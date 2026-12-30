/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeGame

@[expose] public section

/-! # Graph policy cards for stopping, skipping and accepting -/
namespace SAP.Runtime
open Cells


open Policy Planner
set_option synthInstance.maxSize 1024

variable {Ω Γ : Type 1} {R T S F : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Arena S F} {m : Ω → ℕ}
    {C : ∀ x, Fixed.Config (P x).D.X (m x) (P x).k}

variable {q : ∀ x, Fin (P x).k → RecordState} {a : ∀ x, (P x).E}
    {i : ∀ x, (P x).D.Label} {c : ∀ x, Fin (P x).k}


variable [∀ x, DecidableEq (P x).σ]

theorem GameInput.take (h : GameInput e P C) (hq : HasClocks e q)
    (ha : HasEdge e P a) (hi : HasJob e (fun x => (P x).D) i)
    (hc : Runs e (fun x => (c x).val)) (ok : ∀ x, (C x).allowed (i x) (c x)) :
    Runs e (fun x => ((P x).book (C x)).card
      (Graph.take (C x) (P x).G (q x) (a x) (i x) (c x))) := by
  have coin := h.cfg.coin hi hc ok
  have next := h.next hq ha hi hc ok
  have vector := h.cfg.vector hi hc ok
  have loss := (h.arena.info id (Runs.input _) (a := a) ha).2.1
  exact ((hi.profit.sub loss).pair ((coin.prob true).pair (coin.prob false))).pair
    (((next true).pair (next false)).pair (((vector true).pair (vector false)).pair
      (ha.single.pair (hi.pair hc).single)))

private theorem simple_card {S J H : Type} (P : Book S J H) (p : ℚ) (s : P.σ) (f : P.α → P.α) :
    P.card (fixed p s f) =
      ((p,Coin.prob 0 true,Coin.prob 0 false),(P.key s,P.key s),
        (P.coords.map fun j => (P.ref j,(1 : ℚ)),P.coords.map fun j => (P.ref j,(1 : ℚ))),
        P.payload (fixed p s f)) := by
  simp [Book.card,Book.vector,Book.mult,fixed]

theorem GameInput.stop (h : GameInput e P C) :
    Runs e (fun x => ((P x).book (C x)).card (Graph.stop (C x))) := by
  have v := h.cfg.data.ones h.cfg.cols
  have nil : Runs e (fun _ => ([] : StateCode S)) := Runs.const _
  apply ((Runs.const ((0:ℚ),Coin.prob 0 true,Coin.prob 0 false)).pair
    ((nil.pair nil).pair ((v.pair v).pair (.const (([],[]) : Payload F))))).congr
  intro x
  exact (simple_card ((P x).book (C x)) 0 none id).symm

theorem GameInput.skip (h : GameInput e P C)
    {r : ∀ x, RecordState.State (C x).n (m x) (P x).k}
    (hq : HasClocks e (fun x => (r x).val)) (ha : HasEdge e P a) :
    Runs e (fun x => ((P x).book (C x)).card
      (Graph.skip (C x) (P x).G (r x) (a x))) := by
  have v := h.cfg.data.ones h.cfg.cols
  have dest := (h.arena.info id (Runs.input _) (a := a) ha).1
  have loss := (h.arena.info id (Runs.input _) (a := a) ha).2.1
  have next := (dest.pair hq).single
  apply ((loss.neg.pair (.const (Coin.prob 0 true,Coin.prob 0 false))).pair
    ((next.pair next).pair ((v.pair v).pair (ha.single.pair (.const ([] : Picks)))))).congr
  intro x
  exact (simple_card ((P x).book (C x)) (- (P x).G.loss (a x)) (some ((P x).G.dst (a x),r x))
    (fun w => (a x::w.1,w.2))).symm

end SAP.Runtime
