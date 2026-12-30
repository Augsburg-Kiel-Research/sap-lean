/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointProgram
public import SAPKB.JointTrim
public import SAPKB.Threshold

@[expose] public section


/-! The two directional trials recover the pair deletion. The charge
for ordinary tasks only involves the coarse graph. -/
namespace SAP.Quantitative.Cutoff
open Contact Finset Price

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ) (ids : List ι)
    (tag : ι ↪ Fin (Fintype.card ι)) (all : ∀ i, i ∈ ids)
    {s : Finset ι} {y : ι → ℝ} {D : ι → Bool} (hy : X.Fits s y)
    (hd : Position.Sides (classes X k s) y D)

include hy hd all in
theorem joint_score (hp : 0 < X.value s) :
    let P := classes X k s
    Covers X s (jointOutputs X k ids cutWidth (Contact.depth n) tag)
      ((P.mass hp).C - Joint.miss P y D + Joint.loss P y D Joint.K/2^6) := by
  let P := classes X k s
  obtain ⟨a,R,U,d,w,hw,h,rich⟩ := Joint.visibility hy hd ids all
  have hf := Tiny.inward_fits hy a
  have hn : 0 < n := by norm_num [n]
  obtain ⟨hl,hu⟩ := h.ready ids all
  have tl := Grid.anchor_trim (hf.restrict (hl.sub.trans (Position.sub_near P))) hl.anchor hn
  have tu := Grid.anchor_trim ((Lower.reflect hf).restrict (hu.sub.trans (Position.sub_near P)))
    hu.anchor hn
  have hv := jointRecovery X k ids cutWidth (Contact.depth n) tag all hy h tl tu uniform_dissection
  exact ⟨_,joint_mem X k ids cutWidth (Contact.depth n) tag hw d,
    h.gain (outerGeometry X k hy) hp rich hv⟩

end SAP.Quantitative.Cutoff
