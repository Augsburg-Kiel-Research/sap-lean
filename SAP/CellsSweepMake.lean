/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepFinal

@[expose] public section

/-! The compressed input schedule and the certified central solver furnish all data required by an explicit sweep. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


open Cutoff (radius)
namespace Job

def make (X : Instance ι) (k : ℕ) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (M : Menu ι) (narrow : 0 < M.κ ∧ M.κ ≤ 1/10) (side : Bool) (a : ℕ) :
    Job X (Fintype.card ι) where
  T := Fixed.schedule X ids hn all
  R := radius X k
  hr := by
    have hs : 0 ≤ Cutoff.σ := (Rat.cast_nonneg (K := ℝ)).mp
      (Cutoff.cast_σ.symm ▸ Quantitative.sigma_pos.le)
    exact mul_nonneg hs (Cutoff.side_pos X k)
  hc := Cutoff.radius_small X k
  M := M
  narrow := narrow
  side := side
  a := a
  seed := Cutoff.seed X k ids hn all (Fixed.schedule X ids hn all)
  seed_ok := by
    intro l v
    let T := Fixed.schedule X ids hn all
    have hx : Gap.Inside X (univ.filter (Tiny.Layer.contained T l v)) (Cutoff.side X k)
        (Cutoff.seed X k ids hn all T l v) :=
      Cutoff.inside_best X _ (Gap.valid (Cutoff.trial k X.cap_pos).1 ids hn all _)
    have hw : radius X k ≤ Cutoff.side X k := (Cutoff.residual_bounds X k ∅).1
    refine ⟨hx.valid,?_⟩
    intro i hi
    have hh := (mem_filter.mp (hx.sub hi)).2
    exact ⟨hh.1,hh.2,hw.trans (hx.range i hi).1,(hx.range i hi).2.trans (sub_le_sub_left hw _)⟩

end Job

end Scene
end SAP.Quantitative.Saturation
