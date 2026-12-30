/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadRows
public import SAP.CostBroadBits
public import SAP.CellsTimeStock

@[expose] public section

/-! The initial uncompressed table has polynomial size by its construction. Every later table has at most one entry per endpoint pair, boundary-state pair and charge. -/
namespace SAP.Runtime.Low
open Quantitative Quantitative.Trim Quantitative.Trim.Broad Finset
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {Ω Γ : Type 1} {R A S W : Type} [Code R] [Code A] [Code S] [Code W]
    {e : Ω → R} {P : Ω → Book S W}
    {a b c d : ∀ x, (P x).σ} {l r : Ω → ℚ} {G : Ω → Broad.Grid}
    {Q : Ω → Broad.Cell} {j i : ∀ x, (P x).D.Label}
    {v : Ω → ℚ} {k : Ω → ℕ} {n : Ω → ℤ}
    {u w : ∀ x, (P x).Bundle}
    {f g z : ∀ x, (P x).Item}
    {F : ∀ x, (P x).Pages} {p q t : ∀ x, (P x).Batch}

open Turing.MultiTapeTM

theorem Book.pages_bits (B : Book S W) (G : Broad.Grid) (v : ℚ) (j : B.D.Label) (k : ℕ) :
    bits (B.pages G ((B.trial v j).compute G (k+1))) ≤ B.pagesBound G := by
  let T := B.trial v j
  apply bits_map le_rfl
  rintro ⟨l,r⟩ h
  obtain ⟨hl,hr⟩ := List.mem_product.mp h
  rw [bits_pair]
  apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bits_mem h)) _)
  have he : (T.compute G (k+1) (l,r)).length ≤
      B.survey.states.length * B.survey.states.length * (Broad.budget B.D.Label + 1) := by
    rw [Trial.succ hl hr]
    exact Trial.compact_size _ _
  apply bits_map he
  rintro ⟨⟨a,b⟩,f⟩ hf
  obtain ⟨ha,hb,hp,hk,hs⟩ := Trial.stored hl hr hf
  exact B.lineBits G ha hb hp hk hs

theorem HasBook.runWide (h : HasBook e P) (hg : HasGrid e G)
    (hv : Runs e v) (hj : HasJob e (fun x => (P x).D) j) :
    Batch e P (fun x => ((P x).trial (v x) (j x)).run (G x)) := by
  let n := fun x => Fintype.card (P x).D.Label
  let state := fun x k => (P x).pages (G x) (((P x).trial (v x) (j x)).compute (G x) k)
  let t := iterInput e n state
  have hc : HasBook t (fun u => P u.w) := h.pull Lap.w (Runs.input t).fst.fst
  have hd : HasGrid t (fun u => G u.w) := ⟨hg.cells.outer,hg.low.outer,hg.high.outer⟩
  have ht : Records t (fun u => P u.w) (fun u => G u.w) (fun u => v u.w)
      (fun u => j u.w) (fun u => u.i) := Runs.prev
  have hi := h.startRow hg v j
  have hs : Records e P G v j n := by
    refine Runs.iter h.data.card state hi (hc.nextRow hd hv.outer hj.outer ht)
      (hi.size.add (h.pagesBound hg)) ?_
    intro x k _
    cases k with
    | zero => exact Nat.le_add_right _ _
    | succ k => exact Nat.le_add_left_of_le ((P x).pages_bits (G x) (v x) (j x) k)
  exact HasPages.readAt hs (hg.ends.minimum (fun x => (G x).inhabited))
    (hg.ends.maximum (fun x => (G x).inhabited)) (fun x => (G x).l_mem) (fun x => (G x).r_mem)

end SAP.Runtime.Low
