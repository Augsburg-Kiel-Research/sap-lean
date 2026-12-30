/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadPages

@[expose] public section

/-! Construct the initial table and its successor using only the preceding table. -/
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

abbrev Records (e : Ω → R) (P : Ω → Book S W) (G : Ω → Broad.Grid)
    (v : Ω → ℚ) (j : ∀ x, (P x).D.Label) (k : Ω → ℕ) :=
  HasPages e P G (fun x => ((P x).trial (v x) (j x)).compute (G x) (k x))

theorem HasBook.startRow (h : HasBook e P) (hg : HasGrid e G)
    (v : Ω → ℚ) (j : ∀ x, (P x).D.Label) :
    Records e P G v j (fun _ => 0) := by
  let L := fun x => (G x).points ×ˢ (G x).points
  let t := read L e (fun _ z => z)
  have hc : HasBook t (fun u => P u.w) := h.capture
  have ht : Runs t (fun u => u.item) := Runs.slot
  apply (hg.points.product hg.points).select
  apply ht.pair
  apply (hc.blankPool (fun u => v u.w) (fun u => j u.w) ht.fst ht.snd).congr
  intro u
  obtain ⟨hl,hr⟩ := List.mem_product.mp u.mem
  dsimp only [Book.batch]
  rw [← Trial.init hl hr]

theorem HasBook.nextRow (h : HasBook e P) (hg : HasGrid e G)
    (hv : Runs e v) (hj : HasJob e (fun x => (P x).D) j)
    (hk : Records e P G v j k) : Records e P G v j (fun x => k x + 1) := by
  let L := fun x => (G x).points ×ˢ (G x).points
  let t := read L e (fun _ z => z)
  have hc : HasBook t (fun u => P u.w) := h.capture
  have ht : Runs t (fun u => u.item) := Runs.slot
  have hf : Records t (fun u => P u.w) (fun u => G u.w) (fun u => v u.w)
      (fun u => j u.w) (fun u => k u.w) := hk.capture
  apply (hg.points.product hg.points).select
  apply ht.pair
  apply (hc.compressed hj.capture hv.capture hg.capture hf ht.fst ht.snd
    (fun u => (List.mem_product.mp u.mem).1) (fun u => (List.mem_product.mp u.mem).2)).congr
  intro u
  obtain ⟨hl,hr⟩ := List.mem_product.mp u.mem
  dsimp only [Book.batch]
  rw [← Trial.succ hl hr]

end SAP.Runtime.Low
