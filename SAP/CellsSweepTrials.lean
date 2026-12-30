/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepCompare

@[expose] public section

/-! The list of fixed-path trials has constant length. The only remaining parameter here is the explicit path. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Cutoff (radius n)
variable {ι : Type} [DecidableEq ι] [Fintype ι] (X : Instance ι) (L : Scene ι) (k : ℕ)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)

def trials := (List.range n).map (L.solve X k ids hn all)

theorem trials_length : (L.trials X k ids hn all).length = n := by simp [trials]

theorem trials_valid (h : L.Feasible X (radius X k)) (b : Answer ι)
    (hb : b ∈ L.trials X k ids hn all) : X.Valid b := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
  exact (L.solve_spec X k ids hn all a h).1

end Scene

namespace View
open Cutoff (radius Retained)
variable {ι : Type} [DecidableEq ι] [Fintype ι] (Q : View ι) {k : ℕ}
    (hr : Q.P.r = radius Q.X k) (hd : Q.P.d = Cutoff.D k*Q.X.capacity)
    (ht : Retained Q.X k Q.P.s)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)

include hr hd ht in
theorem trials_cover (hp : 0 < Q.X.value Q.P.s) :
    Covers Q.X Q.P.s (Q.scene.trials Q.X k ids hn all) Q.expected := by
  apply Q.covered hp
  intro t ht'
  exact ⟨_,List.mem_map.mpr ⟨t,List.mem_range.mpr (mem_range.mp ht'),rfl⟩,
    (Q.solve hr hd ht ids hn all ht').2⟩

end View

open Cutoff (radius Retained classes full)
variable {ι : Type} [DecidableEq ι] [Fintype ι] {X : Instance ι} {k : ℕ} {s : Finset ι}
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids) {y : ι → ℝ} {D : ι → Bool}

theorem fixedSide (h : Retained X k s) (hy : X.Fits s y) (hd : Position.Sides (classes X k s) y D)
    (hp : 0 < X.value s) (a : Bool)
    (low : ∀ (L : Scene ι), L.Feasible X (radius X k) →
      ∀ t, Covers X s (L.trials X k ids hn all) t → t ≤ 2+2*b) :
    let P := classes X k s
    (P.mass hp).Near → 1/2^32 < (P.mass hp).H → full P ≤ 3*b →
      (P.mass hp).S ≤ (P.mass hp).H + 100*b →
      wt P (prelim P y D) ≤ 1/2^120 → wt P (remain P y D) ≤ 1/2^74 →
      wt P (J P y D a) - wt P (T P y D a) < sideError (P.mass hp).H := by
  intro P hm hh hf hs ho hr
  apply side (w := widths P y a) hp hm hh hf hs ho hr
  intro c
  let Q : View ι := ⟨P,y,D,a,c,hy,hd⟩
  exact low Q.scene (Q.feasible (Cutoff.radius_small X k)) Q.expected
    (Q.trials_cover rfl rfl h ids hn all hp)

end SAP.Quantitative.Saturation
