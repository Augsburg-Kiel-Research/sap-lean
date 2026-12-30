/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeExtrema

@[expose] public section

/-! Fixed sums and a polynomial mesh for the common-cut search. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Thinning

variable {v : Ω → Finset ℚ} {n : Ω → ℕ}

theorem Rationals.sums (h : Rationals e v) (k : ℕ) :
    Rationals e (fun x => exactSums (v x) k) := by
  induction k with
  | zero =>
    simp only [exactSums]
    exact (Runs.const (pack (Function.Embedding.refl ℚ) ({0} : Finset ℚ)))
  | succ k ih =>
    simp only [exactSums]
    refine HasSet.image (HasSet.pairs h ih) _ ?_
    exact HasSet.item.fst.add HasSet.item.snd

theorem Rationals.meshGrid (h : Rationals e v) (hn : Runs e n) :
    Rationals e (fun x => grid (v x) (n x)) := by
  have hm := (((((Runs.const 6).times hn).times hn).plus hn).plus (.const 1)).asRange
  refine HasSet.image (HasSet.pairs (h.sums 3) (HasSet.pairs h hm)) _ ?_
  exact HasSet.item.fst.add (HasSet.item.snd.snd.cast.mul
    (HasSet.item.snd.fst.div ((Runs.const 6).mul hn.cast.capture)))

variable {s : ∀ x, Finset (D x).Label} {f : ∀ x, (D x).Label → ℚ}

theorem Jobs.releases (h : Jobs e D s) (hf : HasTab e D f) :
    Rationals e (fun x => (s x).image (f x)) := by
  have hg : HasTab (visit e D s) (fun u => D u.w) (fun u => f u.w) := hf.capture
  exact h.reals f (hg.apply Jobs.item)

theorem Jobs.ends (h : Jobs e D s) (hf : HasTab e D f) :
    Rationals e (fun x => Windows.ends (D x).X (f x) (s x)) := by
  have hh : Rationals e (fun x => insert 0 ((s x).image (D x).X.height)) :=
    HasSet.insert (h.reals (fun x => (D x).X.height) Jobs.item.height) (.const 0)
  refine HasSet.image (HasSet.pairs (h.releases hf) (hh.meshGrid (HasSet.card h))) _ ?_
  exact HasSet.item.fst.add HasSet.item.snd

end Low

end SAP.Runtime
