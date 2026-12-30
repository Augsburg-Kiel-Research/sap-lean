/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPriceFold
public import SAP.CellsTimeSecond

@[expose] public section

/-! Both price comparisons are polynomial-time algorithms on the original input. The shifts and height thresholds are absolute constants. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative Quantitative.Price
open Quantitative.Price.Layer (size)
variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {p r : Ω → ℚ} {t : ℕ}
    {l u : Ω → ℕ} {H : ∀ x, Tiny.Layer.Table (D x).Label}

theorem HasInput.priceOne (h : HasInput e D) (k : ℕ) (V : Plan) (a t : ℕ) :
    HasAnswer e D (fun x => Price.one (D x).X k (D x).ids (D x).nodup (D x).all
      V a t (D x).schedule) := by
  have hc := h.schedule
  have hs := h.priceIndices (fun x => (D x).schedule) hc.ids V (h.firstSide k) (.const a)
  exact (hc.priceBuild (h.radius k) V t hs (hc.seedEntries k)).get (.const 0) hc.times

theorem HasInput.priceOutputs (h : HasInput e D) (k : ℕ) (V : Plan) :
    HasAnswers e D (fun x => Price.outputs (D x).X k (D x).ids (D x).nodup (D x).all V) := by
  let f := fun x a t => (D x).answer (Price.one (D x).X k (D x).ids (D x).nodup
    (D x).all V a t (D x).schedule)
  apply (Runs.flatMapConst (List.range V.L)
    (f := fun x a => (List.range Price.trials).map (f x a))
    (fun a _ => Runs.mapConst _ (fun t _ => h.priceOne k V a t))).congr
  intro x
  simp only [Price.outputs,List.map_flatMap,List.map_map,Function.comp_def,f,Source.schedule]

theorem price_time (k : ℕ) (V : Plan) :
    ∃ f : Input → List Output, Turing.MultiTapeTM.ComputableInPolyTime f code code ∧
      ∀ D : Source, f D.data = (Price.outputs D.X k D.ids D.nodup D.all V).map D.answer :=
  HasInput.priceOutputs (Runs.input Source.data) k V

end SAP.Runtime
