/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeEdges

@[expose] public section

/-! # The cell board for the first comparison -/
namespace SAP.Runtime
open Cells Quantitative.Cutoff Slit

def Source.first (D : Source) (k : ℕ) : Sheet :=
  ⟨D,Fintype.card D.Label,m D.X k,board D.X k D.ids D.nodup D.all⟩

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

theorem Runs.finRange {n : Ω → ℕ} (h : Runs e n) :
    Scan e (fun x => List.finRange (n x)) (fun _ i => i.val) :=
  h.range.congr fun x => by simp

theorem HasInput.firstSize (_h : HasInput e D) (k : ℕ) :
    Runs e (fun x => m (D x).X k) :=
  (Runs.const (columns 1 (Quantitative.Cutoff.D k) (slit k) (band k))).congr
    fun _ => (counts _ _).2.symm

theorem HasInput.firstLimit (h : HasInput e D) (k : ℕ) :
    Runs e (fun x => limitHeight (D x).X k) :=
  (Runs.const (Quantitative.Cutoff.D k)).mul h.capacity

theorem HasInput.firstSide (h : HasInput e D) (k : ℕ) :
    Runs e (fun x => side (D x).X k) := (Runs.const (band k)).mul h.capacity

theorem HasInput.firstWidth (h : HasInput e D) (k : ℕ) :
    Runs e (fun x => v (D x).X k) :=
  (h.capacity.sub ((Runs.const 2).mul (h.firstSide k))).div (h.firstSize k).cast

theorem HasInput.firstBounds (h : HasInput e D) (k : ℕ) :
    Runs e (fun x => boundaries (side (D x).X k) (v (D x).X k) (m (D x).X k)) := by
  let c := read (fun x => List.finRange (m (D x).X k)) e (fun _ i => i.val)
  have hc : Runs c (fun u => u.item.val) := Runs.item _ _ _
  have hv := h.firstWidth k
  apply Runs.cons (.const 0)
  apply Scan.map (h.firstSize k).finRange
  exact ((h.firstSide k).capture.add (hc.cast.mul hv.capture)).add hv.capture

theorem HasInput.firstGrid (h : HasInput e D) (k : ℕ) :
    Runs e (fun x => positions (D x).X k (D x).ids) := by
  apply ((h.firstBounds k).grid (h.ids.eligible (h.firstLimit k))
    (Slit.count 1 (Quantitative.Cutoff.D k))).congr
  intro x
  rw [← (counts (D x).X k).1]
  rfl

theorem HasInput.first (h : HasInput e D) (k : ℕ) :
    HasSheet e (fun x => (D x).first k) := by
  apply HasSheet.make _ (fun _ => rfl) (Slit.count 1 (Quantitative.Cutoff.D k))
  · intro x i b hyp
    have hp := (trial k (D x).X.cap_pos).1
    rw [← (counts (D x).X k).1]
    exact hp.count.trans (mul_le_mul_of_nonneg_left (of_decide_eq_true hyp) (Nat.cast_nonneg _))
  · refine ⟨h,h.firstGrid k,?_⟩
    intro Γ S _ p r hr i b hi _
    exact ((h.firstLimit k).base (p := p) hr).le hi.height

end SAP.Runtime
