/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeEpisodeMenu

@[expose] public section

/-! Uniformly running the chosen slab or near-origin search for each guessed pair. -/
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
variable {m n : ∀ x, Trim.Scene.Mark (D x).Label}
    {y z : ∀ x, Trim.Scene.Route (D x).Label}
variable {j' : ∀ x, (D x).Label}
variable {v' : ∀ x, Trim.Piece (D x).Label (Trim.Scene.Route (D x).Label)}
    {u : ∀ x, Answer (D x).Label}
    {f : ∀ x, Trim.Scene.Search (D x).Label}

abbrev InScene (e : Ω → R) (D : Ω → Source) (s : ∀ x, Finset (D x).Label)
    (f : ∀ x, Trim.Scene.Search (D x).Label) :=
  ∀ {Γ : Type 1} {B : Type} [Code B] (g : Γ → Ω) {z : Γ → B},
    Runs z (fun y => e (g y)) → ∀ {a : ∀ y, Trim.Scene (D (g y)).Label},
      HasEpisode z (fun y => D (g y)) a →
      HasInput z (fun y => D (g y)) → Jobs z (fun y => D (g y)) (fun y => s (g y)) →
      ∀ {m n : ∀ y, Trim.Scene.Mark (D (g y)).Label},
        HasBoundary z (fun y => D (g y)) m → HasBoundary z (fun y => D (g y)) n →
        HasPieces z (fun y => casebook (D (g y)) (s (g y)) (a y))
          (fun y => f (g y) (a y) (m y) (n y))

theorem search (hd : HasInput e D) (hs : Jobs e D s)
    (hf : InScene e D s f) : HasSearch e D s f := by
  intro Γ B _ g z hz a ha Γ' B' _ p t ht m n hm hn
  have hh := hz.base (p := p) ht
  have hc : HasEpisode t (fun y => D (g (p y))) (fun y => a (p y)) := ha.base (p := p) ht
  exact hf (g ∘ p) hh hc (hd.base (p := g ∘ p) hh) (hs.base (p := g ∘ p) hh)
    (m := m) (n := n) hm hn

end Low

end SAP.Runtime
