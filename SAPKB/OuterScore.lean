/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterProgram
public import SAPKB.Threshold

@[expose] public section

/-! Preliminary deletion, including all choices of the comparison
and both contact and dissection losses. -/
namespace SAP.Quantitative.Cutoff
open Contact Finset Price
open Saturation (prelim)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ) (ids : List ι)
    (tag : ι ↪ Fin (Fintype.card ι)) (all : ∀ i, i ∈ ids)
    {s : Finset ι} {y : ι → ℝ} {D : ι → Bool} (hy : X.Fits s y)
    (hd : Position.Sides (classes X k s) y D)

include hy hd all in
theorem outer_score (hp : 0 < X.value s) :
    let P := classes X k s
    ∃ a : Bool, Covers X s (outerOutputs X k ids cutWidth (Contact.depth n) tag)
      ((P.mass hp).C - short P - wt P (Position.extraNames P y D a) + wt P (prelim P y D)/8) := by
  let P := classes X k s
  have g := outerGeometry X k hy
  obtain ⟨a,far,col,r,h,hr⟩ := Outer.choose P y D
  obtain ⟨hl,hu⟩ := h.bands g hd
  have hf := Tiny.inward_fits hy a
  have hn : 0 < n := by norm_num [n]
  have tl := Grid.trim (hf.restrict hl.sub) g.pos g.unit hl.tight hn
  have tu := Grid.trim ((Lower.reflect hf).restrict hu.sub) g.pos g.unit hu.tight hn
  have hv := outerRecovery X k ids cutWidth (Contact.depth n) tag all hf
    h.chosen hl hu tl tu uniform_dissection
  exact ⟨a,_,outer_mem X k ids cutWidth (Contact.depth n) tag far,h.gain g hp hr hv⟩

include hy hd all in
theorem outer_bound (hn : ids.Nodup) (hs : Retained X k s) (hp : 0 < X.value s)
    (near : ((classes X k s).mass hp).Near)
    (hi : ∀ t, Covers X s (highOutputs X k ids hn all) t → t ≤ 2+b)
    (ho : ∀ t, Covers X s (outerOutputs X k ids cutWidth (Contact.depth n) tag) t → t ≤ 2+b) :
    let P := classes X k s
    wt P (prelim P y D) ≤ 96*b ∧ wt P (prelim P y D) ≤ 1/2^120 := by
  let P := classes X k s
  obtain ⟨a,ha⟩ := outer_score X k ids tag all hy hd hp
  obtain ⟨_,sh,_,extra,_⟩ := high_bounds X k ids hn all s hs hy hd hp near hi
  have he : wt P (Position.extraNames P y D a) ≤ 6*b := extra a
  have hb : wt P (prelim P y D) ≤ 96*b := by linarith only [ho _ ha,near.c_low,he,sh]
  exact ⟨hb,hb.trans (by norm_num [b])⟩

end SAP.Quantitative.Cutoff
