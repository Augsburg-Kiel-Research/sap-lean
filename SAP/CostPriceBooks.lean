/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPriceCells
public import SAP.CellsTimePositionWeave

@[expose] public section

/-! The price grid is independent of the rewards in the gap table. Its total encoded length bounds all of its coordinates. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative Quantitative.Price
open Quantitative.Price.Layer (size)

namespace Source
variable (D : Source) (V : Plan) (t : ℕ) (ks : List ℤ)

def priceGrid (p : ℚ) :=
  (List.finRange (size t)).map fun c => (Layer.lo p t D.X.capacity (Layer.index t c),width t p)

def priceBook := ks.map (fun k => D.priceGrid t (V.scale k))

theorem price_bits {k : ℤ} (hk : k ∈ ks) (c : Fin (size t)) :
    bits (Layer.lo (V.scale k) t D.X.capacity (Layer.index t c),width t (V.scale k)) ≤
      bits (D.priceBook V t ks) := by
  have hh : D.priceGrid t (V.scale k) ∈ D.priceBook V t ks := List.mem_map_of_mem hk
  apply le_trans _ (bits_mem hh)
  exact bits_mem (List.mem_map_of_mem (List.mem_finRange c))

theorem price_addr_bits {k : ℤ} (hk : k ∈ ks) (c : Price.Place t) :
    bits (Layer.lo (V.scale k) t D.X.capacity c) ≤ bits (D.priceBook V t ks) := by
  have hb := D.price_bits V t ks hk ((Layer.index t).symm c)
  rw [Equiv.apply_symm_apply,bits_pair] at hb
  omega

end Source

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {p r : Ω → ℚ} {t : ℕ}
    {l u : Ω → ℕ} {H : ∀ x, Tiny.Layer.Table (D x).Label}

theorem HasInput.priceGrid (h : HasInput e D) (hp : Runs e p) (t : ℕ) :
    Runs e (fun x => (D x).priceGrid t (p x)) := by
  apply Runs.mapConst (List.finRange (size t))
  intro c _
  exact (h.priceLo hp (Layer.index t c)).pair (hp.priceWidth t)

theorem HasInput.priceBook (h : HasInput e D) (V : Plan) (t : ℕ)
    {ks : Ω → List ℤ} (hk : Runs e ks) :
    Runs e (fun x => (D x).priceBook V t (ks x)) := by
  have hc : HasInput (read ks e (fun _ z => z)) (fun u => D u.w) := h.capture
  exact hk.select (fun x k => (D x).priceGrid t (V.scale k)) (hc.priceGrid (Runs.slot.priceScale V) t)

end SAP.Runtime
