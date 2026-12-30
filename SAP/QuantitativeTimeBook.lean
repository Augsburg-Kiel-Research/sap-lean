/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeJobs

@[expose] public section

/-! Interface for computing the path surveys in the multi-task channel search. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim
namespace Low
set_option synthInstance.maxSize 1024

structure Book (S A : Type) [Code A] where
  D : Source
  σ : Type
  [dec : DecidableEq σ]
  W : Type
  survey : Survey σ W
  test : Test D.Label σ
  key : σ ↪ S
  path : W → A
  limit : ℕ
  bound : ∀ {l r a b w}, survey.Path l r a b w → bits (path w) ≤ limit

attribute [instance] Book.dec

namespace Book
variable {S W : Type} [Code W] (P : Book S W)

abbrev Piece := Trim.Piece P.D.Label P.W
abbrev Matrix := Trim.Matrix P.D.Label P.σ P.W
abbrev pair := P.key.prodMap P.key
def piece (p : P.Piece) := (P.path p.route,P.D.answer p.jobs)
def cell (v : (P.σ × P.σ) × P.Piece) := (P.pair v.1,P.piece v.2)

end Book

variable {Ω Γ : Type 1} {R S W B : Type} [Code R] [Code S] [Code W] [Code B]
    {e : Ω → R} {P : Ω → Book S W}
    {a b : ∀ x, (P x).σ} {l r : Ω → ℚ}
    {i : ∀ x, (P x).D.Label} {v w : ∀ x, (P x).W}
    {p q : ∀ x, (P x).Piece}


abbrev HasMark (e : Ω → R) (P : Ω → Book S W) (a : ∀ x, (P x).σ) :=
  Runs e (fun x => (P x).key (a x))
abbrev HasWord (e : Ω → R) (P : Ω → Book S W) (w : ∀ x, (P x).W) :=
  Runs e (fun x => (P x).path (w x))
abbrev HasPiece (e : Ω → R) (P : Ω → Book S W) (p : ∀ x, (P x).Piece) :=
  Runs e (fun x => (P x).piece (p x))
abbrev HasPieces (e : Ω → R) (P : Ω → Book S W) (l : ∀ x, List (P x).Piece) :=
  Scan e l (fun x => (P x).piece)
abbrev HasMatrix (e : Ω → R) (P : Ω → Book S W) (M : ∀ x, (P x).Matrix) :=
  Scan e M (fun x => (P x).cell)


structure HasBook (e : Ω → R) (P : Ω → Book S W) : Prop where
  data : HasInput e (fun x => (P x).D)
  states : Scan e (fun x => (P x).survey.states) (fun x => (P x).key)
  limit : Bound e (fun x => (P x).limit)
  getOptions : ∀ {Γ : Type 1} {B : Type} [Code B] (f : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (f y)) → ∀ {l r : Γ → ℚ} {a b : ∀ y, (P (f y)).σ},
      Runs z l → Runs z r → HasMark z (fun y => P (f y)) a → HasMark z (fun y => P (f y)) b →
      Scan z (fun y => (P (f y)).survey.options (l y) (r y) (a y) (b y))
        (fun y => (P (f y)).path)
  getPay : ∀ {Γ : Type 1} {B : Type} [Code B] (f : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (f y)) → ∀ {w : ∀ y, (P (f y)).W},
      HasWord z (fun y => P (f y)) w → Runs z (fun y => (P (f y)).survey.pay (w y))
  getJoin : ∀ {Γ : Type 1} {B : Type} [Code B] (f : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (f y)) → ∀ {v w : ∀ y, (P (f y)).W},
      HasWord z (fun y => P (f y)) v → HasWord z (fun y => P (f y)) w →
      HasWord z (fun y => P (f y)) (fun y => (P (f y)).survey.join (v y) (w y))
  getTest : ∀ {Γ : Type 1} {B : Type} [Code B] (f : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (f y)) → ∀ {i : ∀ y, (P (f y)).D.Label} {l : Γ → ℚ}
      {a : ∀ y, (P (f y)).σ}, HasJob z (fun y => (P (f y)).D) i → Runs z l →
      HasMark z (fun y => P (f y)) a → Runs z (fun y => (P (f y)).test (i y) (l y) (a y))

end Low

end SAP.Runtime
