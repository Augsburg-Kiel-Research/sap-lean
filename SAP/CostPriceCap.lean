/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPriceBits
public import SAP.CellsTimeAdvance

@[expose] public section

/-! A common address bound for every suffix of the list of price scales. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative Quantitative.Price
open Quantitative.Price.Layer (size)

namespace Source
variable (D : Source) {m : ℕ} (T : Schedule D.X m) (V : Plan) (r : ℚ)
    (t : ℕ) (H : Tiny.Layer.Table D.Label) (ks : List ℤ)

def priceCap (c d : ℕ) :=
  bits (0:ℚ) + bits (D.matrix m H) + bits (D.positionArrivals T) + bits (D.priceBook V t ks) +
    D.boxBound Cutoff.η (bits (D.priceBook V t ks)) c d

theorem priceSmall {c d : ℕ} (rate : FillRate c d) {us : List ℤ} (hu : us ⊆ ks) :
    D.Small (D.priceCap T V t H ks c d) (Layer.build T V r t H us) := by
  induction us with
  | nil =>
    intro l u i
    rw [Layer.build]
    apply (D.cache_bits m H l u i).trans
    unfold priceCap
    omega
  | cons k us ih =>
    rw [Layer.build]
    have hh := ih (List.tail_subset _ |>.trans hu)
    split
    · apply D.cache_preserves
      · apply D.price_step_bits T V r t rate (hu List.mem_cons_self) _ hh <;>
          unfold priceCap <;> omega
      · unfold priceCap; omega
    · exact hh

theorem priceFixed :
    Tiny.Layer.cache m (Layer.build T V r t H ks) = Layer.build T V r t H ks := by
  induction ks with
  | nil => exact cache_idem _ _
  | cons k ks ih =>
    rw [Layer.build]
    split
    · exact cache_idem _ _
    · exact ih

end Source

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {p r : Ω → ℚ} {t : ℕ}
    {l u : Ω → ℕ} {H : ∀ x, Tiny.Layer.Table (D x).Label}

theorem HasSchedule.priceCap (h : HasSchedule e D T) (V : Plan) (t : ℕ)
    (hd : HasMatrix e D m H) {ks : Ω → List ℤ} (hk : Runs e ks) (c d : ℕ) :
    Runs e (fun x => (D x).priceCap (T x) V t (H x) (ks x) c d) := by
  have he := (h.data.priceBook V t hk).length
  exact ((((Runs.const (bits (0:ℚ))).plus hd.length).plus h.positionArrivals.length).plus he).plus
    (h.data.boxBound Cutoff.η he c d)

end SAP.Runtime
