/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepExperiment

@[expose] public section

/-! The saturation comparison uses only the input trial list. Both orientations and all shifts are enumerated by the same solver. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny


open Cutoff (radius Retained classes full)
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι} {k : ℕ} {s : Finset ι}
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids) {y : ι → ℝ} {D : ι → Bool}

def sweepOutputs (X : Instance ι) (k : ℕ) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids) :=
  ([false,true] ×ˢ List.range Cutoff.n).map fun z => (experiment X k ids hn all z.1 z.2).run

theorem sweep_length (X : Instance ι) (k : ℕ) :
    (sweepOutputs X k ids hn all).length = 2*Cutoff.n := by
  rw [sweepOutputs,List.length_map,List.length_product,List.length_range]; rfl

theorem sweep_valid (b : Answer ι) (hb : b ∈ sweepOutputs X k ids hn all) : X.Valid b := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
  exact Scene.Job.valid _

theorem View.sweep_cover (Q : View ι) (hr : Q.P.r = radius Q.X k)
    (hd : Q.P.d = Cutoff.D k * Q.X.capacity) (ht : Retained Q.X k Q.P.s)
    (hp : 0 < Q.X.value Q.P.s) : Covers Q.X Q.P.s (sweepOutputs Q.X k ids hn all) Q.expected := by
  have hm : 0 < Fintype.card ι := by
    have hh : Q.P.s.Nonempty := nonempty_of_ne_empty (fun he => by
      rw [he] at hp
      simp [Instance.value] at hp)
    exact card_pos.mpr hh |>.trans_le (card_le_univ _)
  apply Q.covered hp
  intro t ht'
  refine ⟨_,List.mem_map.mpr ⟨(Q.a,t),List.mem_product.mpr ⟨?_,
    List.mem_range.mpr (mem_range.mp ht')⟩,rfl⟩,Q.experiment_score ids hn all hr hd ht hm ht'⟩
  cases Q.a <;> simp

theorem sweepSide (h : Retained X k s) (hy : X.Fits s y) (hd : Position.Sides (classes X k s) y D)
    (hp : 0 < X.value s) (a : Bool)
    (low : ∀ t, Covers X s (sweepOutputs X k ids hn all) t → t ≤ 2+2*b) :
    let P := classes X k s
    (P.mass hp).Near → 1/2^32 < (P.mass hp).H → full P ≤ 3*b →
      (P.mass hp).S ≤ (P.mass hp).H + 100*b →
      wt P (prelim P y D) ≤ 1/2^120 → wt P (remain P y D) ≤ 1/2^74 →
      wt P (J P y D a) - wt P (T P y D a) < sideError (P.mass hp).H := by
  intro P hm hh hf hs ho hr
  apply side (w := widths P y a) hp hm hh hf hs ho hr
  intro c
  let Q : View ι := ⟨P,y,D,a,c,hy,hd⟩
  exact low Q.expected (Q.sweep_cover ids hn all rfl rfl h hp)

end SAP.Quantitative.Saturation
