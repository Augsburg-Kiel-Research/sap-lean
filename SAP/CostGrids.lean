/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostInterval
public import SAP.PriceList
public import SAP.CellsBinsPalette

@[expose] public section

/-! All logarithmic scale counts are computed from the binary numerators
and denominators of the actual rational residuals. The inputs may have
exponentially large or small nonzero values. -/
namespace SAP.Runtime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}

open Quantitative Quantitative.Price Cells
open Quantitative.Cutoff (n)

namespace Runs

theorem sumN {v : Ω → List ℕ} (h : Runs e v) : Runs e (fun x => (v x).sum) :=
  h.call unary_sum

variable {a : Ω → ℕ} {k : Ω → ℤ}

theorem group (h : Runs e k) (s : Runs e a) :
    Runs e (fun x => Tiny.group (a x) (k x)) :=
  ((h.divZ (.const 306) (fun _ => by decide)).subZ s.intCast).divZ
    (.const n) (fun _ => Tiny.shifts_pos)

theorem first (h : Runs e k) (s : Runs e a) :
    Runs e (fun x => Tiny.first (a x) (k x)) :=
  (s.intCast.addZ (h.scaleZ (.const n))).scaleZ (.const 306)

theorem rank {q : Ω → ℚ} (h : Runs e q) (s : Runs e a) :
    Runs e (fun x => Saturation.Palette.rank (a x) (q x)) :=
  (h.level.divZ (.const 8) (fun _ => by decide)).group s

theorem phase (h : Runs e k) (V : Plan) : Runs e (fun x => V.phase (k x)) :=
  (h.modZ (.const V.L)).toNat

theorem priceScale (h : Runs e k) (V : Plan) : Runs e (fun x => V.scale (k x)) :=
  (Runs.const V.v).zpow h

end Runs

variable {D : Ω → Source} {m : Ω → ℕ}
    (T : ∀ x, Schedule (D x).X (m x))

theorem HasInput.periods (h : HasInput e D) (hl : HasJobs e D (fun x => (T x).ids)) :
    Runs e (fun x => Layer.periods (T x)) := by
  apply (Runs.const 602).plus
  apply Runs.sumN
  apply Scan.map hl
  exact (h.capacity.capture.sub (Runs.item _ _ _).fst.snd.snd.fst).level.absZ

theorem HasInput.span (h : HasInput e D) (hl : HasJobs e D (fun x => (T x).ids))
    {a : Ω → ℕ} (ha : Runs e a) :
    Runs e (fun x => Tiny.Layer.span (T x) (a x)) := by
  apply Runs.sumN
  apply Scan.map hl
  exact ((h.capacity.capture.sub (Runs.item _ _ _).fst.snd.snd.fst).level.group ha.capture).absZ

end SAP.Runtime
