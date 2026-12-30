/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceWhole

@[expose] public section

/-! Price trials at a fixed cutoff. All gap entries solve the same
subproblems as in the second comparison. -/
namespace SAP.Quantitative.Price
open Finset Cells
open Cutoff (seed classes radius side payment Retained e)
open Layer (indices series build)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (V : Plan) (r t : ℕ) {m : ℕ} (T : Schedule X m)

def one :=
  build T V (radius X k) t (seed X k ids hn all T) (indices T V (side X k) r) 0 m

theorem seed_safe : Layer.Sound T (side X k) (seed X k ids hn all T) := by
  intro l u _ _
  have hx : Gap.Inside X (univ.filter (Tiny.Layer.contained T l u)) (side X k)
      (seed X k ids hn all T l u) :=
    Cutoff.inside_best X _ (Gap.valid (Cutoff.trial k X.cap_pos).1 ids hn all _)
  exact ⟨hx.valid,fun _ hi => (mem_filter.mp (hx.sub hi)).2,hx.range⟩

theorem one_valid : X.Valid (one X k ids hn all V r t T) := by
  have b := Layer.sound (ρ := radius X k) (t := t) (series T V (side X k) r)
    (Cutoff.residual_bounds X k ∅).2.2.le (seed_safe X k ids hn all T) (Cutoff.side_pos X k)
    (fun j _ => (mul_pos mp (V.positive j)).le)
  exact (b 0 m (Nat.zero_le _) le_rfl).valid

def outputs : List (Answer ι) :=
  let T := Board.clock X ids hn all
  (List.range V.L).flatMap fun r =>
    (List.range trials).map fun t => one X k ids hn all V r t T

theorem valid (b : Answer ι) (hb : b ∈ outputs X k ids hn all V) : X.Valid b := by
  obtain ⟨r,_,h⟩ := List.mem_flatMap.mp hb
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  exact one_valid X k ids hn all V r t _

variable (s : Finset ι) (h : Retained X k s) {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    (hy : X.Fits s y) (hd : Position.Sides (classes X k s) y D)
    {U : Finset ι} (hu : U ⊆ (graph (classes X k s) y D V.δ).left a)

include h hy hd hu in
theorem one_bench (ht : t ∈ range trials) :
    (1-8*e)*bench (classes X k s) V y D a U r t ≤ X.value (one X k ids hn all V r t T).tasks := by
  let P : Classes ι := ⟨X,s,Cutoff.limitHeight X k,Cutoff.σ*(Cutoff.band k*X.capacity),Cutoff.σ⟩
  let Q := filtered P V y a U r
  have sub : Q.s ⊆ s := (base hu r).1
  have hy' := hy.restrict sub
  have ho : ∀ i, payment Q i ≠ 0 → ∀ j ∈ marks P V y a U r, ¬X.Meet i j := by
    rw [← (show Q.H = marks P V y a U r from (base hu r).2.1)]
    exact Cutoff.pay_open X k Q.s hy'
  have hg (l u) (_ : l ≤ u) (_ : u ≤ m) (_ : Tiny.Layer.clean P T l)
      (_ : Tiny.Layer.clean P T u) :
      Tiny.Layer.credit T (payment Q) l u ≤ X.value (seed X k ids hn all T l u).tasks :=
    Cutoff.seed_score X k ids hn all T Q.s (fun _ hi => h _ (sub hi)) hy' l u
  have hh := Layer.covers (P := P) (T := T) (base := seed X k ids hn all T) (w := payment Q) (t := t) (r := r) (V := V) (U := U) (a := a) hy hd rfl (Cutoff.radius_small X k) hu ht ho
    (series T V (side X k) r) (Cutoff.residual_bounds X k s).2.2.le
    (seed_safe X k ids hn all T) hg
  exact (Layer.billed (P := P) T hu r t).trans (Layer.full (P := P) (w := payment Q) (r := r) (t := t) (R := side X k) T hy hu (band_fits X k s) hh)

include h hy hd hu in
theorem offer_score (hp : 0 < X.value s) (hr : r ∈ range V.L) :
    Covers X s (outputs X k ids hn all V) (offer (classes X k s) V y D a U hp r) := by
  refine price_score (classes X k s) V y D a U r hp hu (outputs X k ids hn all V) ?_
  intro t ht
  let B := Board.clock X ids hn all
  exact ⟨one X k ids hn all V r t B,List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (mem_range.mp hr),
    List.mem_map.mpr ⟨t,List.mem_range.mpr (mem_range.mp ht),rfl⟩⟩,
    one_bench X k ids hn all V r t B s h hy hd hu ht⟩

end SAP.Quantitative.Price
