/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeBeam
public import SAP.RuntimeColors

@[expose] public section

/-! # The complete joint dissection algorithm -/
namespace SAP.Runtime
open Quantitative.Cutoff Contact Turing.MultiTapeTM


variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {l : ∀ x, List (D x).Label} {w : ∀ x, (D x).Label → Bool} {v : Ω → List ℚ}

theorem Runs.jointAnchors (h : Runs e v) (B : ℚ) :
    Runs e (fun x => Joint.anchors B (v x)) := by
  apply Runs.append
  · apply Runs.append ((Runs.const 0).cons h)
    apply Runs.selectMany h
    apply Runs.selectMany h.capture
    apply Runs.select (.const (List.range (⌈B⌉₊+2)))
    exact Runs.slot.capture.capture.add (Runs.slot.cast.mul Runs.slot.capture)
  · apply Runs.select h
    exact Runs.slot.div (.const 2)

theorem HasJobs.jointList (h : HasJobs e D l) (hd : HasInput e D) (k m : ℕ) :
    HasPlaces e D (fun x => Joint.list (D x).X (l x) Joint.K (limitHeight (D x).X k)
      m (q (D x).X k)) := by
  have g : Runs e (fun x => Joint.grid (D x).X (l x) Joint.K m) :=
    (h.heights.jointAnchors Joint.K).grid h.heights m
  have lim : Runs e (fun x => limitHeight (D x).X k) :=
    (Runs.const (Quantitative.Cutoff.D k)).mul hd.capacity
  apply h.candidates hd g
  apply ((g.floors h.heights).grid (h.eligible lim)
    (Slit.count 1 (Quantitative.Cutoff.D k))).congr
  intro x
  rw [← (counts (D x).X k).1]
  rfl

theorem HasJobs.jointTable (h : HasJobs e D l) (hd : HasInput e D) (k W m : ℕ)
    (hw : HasTab e D w) (d : Bool) :
    HasAnswer e D (fun x => jointTable (D x).X k (l x) W m (D x).tag (w x) d) :=
  (h.jointList hd k m).jointSolve hd hw Joint.K
    ((Runs.const σ).mul ((Runs.const (band k)).mul hd.capacity)) d
    (fun _ _ hp => Drawing.starts hp) ((W+2)^4) ((W+2)^8) (W+1) (jointWidth k W)

theorem HasJobs.jointOutputs (h : HasJobs e D l) (hd : HasInput e D) (k W m : ℕ) :
    HasAnswers e D (fun x => jointOutputs (D x).X k (l x) W m (D x).tag) := by
  let c := read (fun x => Joint.Color.colors (D x).X (l x)) e (fun x => (D x).tab (A := Bool))
  have hl : HasJobs c (fun u => D u.w) (fun u => l u.w) := h.capture
  have hw : HasTab c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have table := hl.jointTable hd.capture k W m hw
  apply Scan.bind (h.colors hd)
  exact (table false).cons (table true).single

theorem joint_time (k W m : ℕ) :
    ∃ f : Input → List Output, ComputableInPolyTime f code code ∧
      ∀ D : Source, f D.data = (jointOutputs D.X k D.ids W m D.tag).map D.answer :=
  HasJobs.jointOutputs (HasInput.ids (Runs.input Source.data)) (Runs.input Source.data) k W m

end SAP.Runtime
