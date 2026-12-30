/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeCrop
public import SAP.CellsTimeFirst

@[expose] public section

/-! Gap boards have an unchanged time axis. Their explicit grid and cell origins are translated to zero. -/
namespace SAP.Runtime
open Cells


open Quantitative.Cutoff Slit
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {U : ∀ x, Finset (D x).Label}
    {b : ∀ x, Answer (D x).Label} {r : Ω → ℚ}

abbrev Source.inner (D : Source) (k : ℕ) (U : Finset D.Label) :=
  D.crop U (side D.X k) (Gap.margin (trial k D.X.cap_pos).1)

def Source.gap (D : Source) (k : ℕ) (U : Finset D.Label) : Sheet :=
  ⟨D.inner k U,Fintype.card D.Label,m D.X k,
    Gap.board (trial k D.X.cap_pos).1 D.ids D.nodup D.all U⟩

theorem HasInput.innerBounds (h : HasInput e D) (k : ℕ) :
    Runs e (fun x => boundaries 0 (v (D x).X k) (m (D x).X k)) := by
  let c := read (fun x => List.finRange (m (D x).X k)) e (fun _ i => i.val)
  have hc : Runs c (fun u => u.item.val) := Runs.item _ _ _
  have hv := h.firstWidth k
  apply Runs.cons (.const 0)
  apply Scan.map (h.firstSize k).finRange
  exact ((Runs.const 0).add (hc.cast.mul hv.capture)).add hv.capture

theorem HasSubset.gapGate (h : HasSubset e D U) (hd : HasInput e D) (k : ℕ) :
    Gate e (fun x => (D x).inner k (U x))
      (fun x => ((D x).gap k (U x)).B.grid) (fun x => ((D x).gap k (U x)).B.permit) := by
  have data := h.crop hd (hd.firstSide k) (fun x => Gap.margin (trial k (D x).X.cap_pos).1)
  refine ⟨data,?_,?_⟩
  · apply ((hd.innerBounds k).grid (hd.ids.eligible (hd.firstLimit k))
      (Slit.count 1 (Quantitative.Cutoff.D k))).congr
    intro x
    rw [← (counts (D x).X k).1]
    rfl
  · intro Γ S _ p r hr i b hi _
    exact ((hd.firstLimit k).base (p := p) hr).le hi.height

theorem HasSubset.gapSheet (h : HasSubset e D U) (hd : HasInput e D) (k : ℕ) :
    HasSheet e (fun x => (D x).gap k (U x)) := by
  apply HasSheet.make (h.gapGate hd k) (fun _ => rfl) (Slit.count 1 (Quantitative.Cutoff.D k))
  intro x i b hyp
  have hp := (trial k (D x).X.cap_pos).1
  change (D x).X.capacity - 2*side (D x).X k ≤ _ * (D x).X.height i
  rw [← (counts (D x).X k).1]
  apply (sub_le_self _ (mul_nonneg (by norm_num) hp.margin)).trans
  exact hp.count.trans (mul_le_mul_of_nonneg_left (of_decide_eq_true hyp) (Nat.cast_nonneg _))

theorem HasSubset.gapSlots (h : HasSubset e D U) (hd : HasInput e D) (k : ℕ) :
    HasSlots e (fun x => (D x).gap k (U x)) := by
  have hs := h.gapSheet hd k
  have hi := hs.gate.data
  let Y := fun x => ((D x).gap k (U x)).D
  let c := read (fun x => (Y x).ids) e (fun x => (Y x).job)
  have hc : HasInput c (fun u => Y u.w) := hi.capture
  have hj : HasJob c (fun u => Y u.w) (fun u => u.item) := HasJobs.item
  refine ⟨hs,hd.card,hd.firstSize k,?_,?_,?_,?_⟩
  · apply hi.tab
    exact hc.rank hj.start
  · apply hi.tab
    exact (hc.rank hj.stop).subN (.const 1)
  · apply (hd.firstSize k).columns
    exact (Runs.const 0).add ((Runs.item (fun x => List.finRange (m (D x).X k)) e
      (fun _ i => i.val)).cast.mul (hd.firstWidth k).capture)
  · apply (hd.firstSize k).columns
    exact (hd.firstWidth k).capture

end SAP.Runtime
