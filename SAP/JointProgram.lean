/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointRecover
public import SAP.JointGain
public import SAP.OuterProgram

@[expose] public section


namespace SAP.Quantitative.Cutoff
open Contact Finset Dissection
open Contact.Drawing (Dissections)
open Joint (K)

variable {ι : Type} (X : Instance ι) (k : ℕ) (ids : List ι)
    (W m : ℕ)

def jointWidth (k W : ℕ) := 1 + ((W+1)+1)*(W+2)^8 * Joint.rate 1 (D k) K

theorem jointWidth_eq : jointWidth k W =
    1 + ((W+1)+1)*(W+2)^8 * Joint.rate X.capacity (limitHeight X k) K := by
  have e : X.capacity / (D k * X.capacity) = 1 / D k := by
    rw [← div_div, div_right_comm, div_self X.cap_pos.ne']
  rw [jointWidth,limitHeight,Joint.rate,Joint.rate,e]

variable [Fintype ι] [DecidableEq ι] (tag : ι ↪ Fin (Fintype.card ι))

def jointTable (w : ι → Bool) (d : Bool) :=
  Joint.solve (Joint.list X ids K (limitHeight X k) m (q X k)) K (σ*(band k*X.capacity))
    w d tag ((W+2)^4) ((W+2)^8) (W+1) (jointWidth k W)

def jointOutputs :=
  (Joint.Color.colors X ids).flatMap fun w =>
    [jointTable X k ids W m tag w false,jointTable X k ids W m tag w true]

theorem joint_mem {w : ι → Bool} (hw : w ∈ Joint.Color.colors X ids) (d : Bool) :
    jointTable X k ids W m tag w d ∈ jointOutputs X k ids W m tag := by
  apply List.mem_flatMap.mpr
  exact ⟨_,hw,by cases d <;> simp⟩

theorem joint_valid (z : Answer ι) (hz : z ∈ jointOutputs X k ids W m tag) : X.Valid z := by
  obtain ⟨w,_,hz⟩ := List.mem_flatMap.mp hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl|rfl <;> exact Joint.valid _ _ _ _ _ _ _ _ _ _

variable {s : Finset ι} {y : ι → ℝ} {D : ι → Bool} {a d : Bool} {U : Finset ι}
    {w : ι → Bool} {R : Joint.Pins (classes X k s) y D a K}

theorem jointRecovery (all : ∀ i, i ∈ ids) (hy : X.Fits s y) (h : Joint.Visible R U d w)
    (tl : Joint.Trim X (Joint.lower (classes X k s) y D a U) (Tiny.inward X y a)
      (Joint.anchors K (ids.map X.height)) e m)
    (tu : Joint.Trim X (Joint.edge (classes X k s) y D (!a)) (reflect X (Tiny.inward X y a))
      (Joint.anchors K (ids.map X.height)) e m)
    (dis : Dissections ((W+2)^4) ((W+2)^8) (W+1) (e/4)) :
    (1-2*e)*((1-e)*Joint.benchmark (classes X k s) y D U) ≤
      X.value (jointTable X k ids W m tag w d).tasks := by
  obtain ⟨t,F,hv⟩ := Joint.Visible.selected
    (P := ⟨X,s,limitHeight X k,σ*(band k*X.capacity),σ⟩) (n := q X k)
    h (outerGeometry X k hy) ids all (trial k X.cap_pos).1.medium
    (trial k X.cap_pos).1.count (by norm_num [e,n]) tl tu
  have he : 0 ≤ 1-2*e := by norm_num [e,n]
  exact (mul_le_mul_of_nonneg_left hv he).trans (Joint.Drawing.recover
    (P := ⟨X,s,limitHeight X k,σ*(band k*X.capacity),σ⟩) (cap := jointWidth k W)
    F tag (trial k X.cap_pos).1.medium (by norm_num [e,n]) dis (jointWidth_eq X k W).symm.le)

end SAP.Quantitative.Cutoff
