/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPrices
public import SAP.CellsTimeSchedule
public import SAP.CostBoard
public import SAP.PriceAlgorithm

@[expose] public section

/-! All columns of one price trial have the same width. Their indices depend only on the trial. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative Quantitative.Price
open Quantitative.Price.Layer (size)
variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {p r : Ω → ℚ} {t : ℕ}
    {l u : Ω → ℕ} {H : ∀ x, Tiny.Layer.Table (D x).Label}

theorem fixedColumns {k : ℕ} {f : Ω → Fin k → A} (h : ∀ c, Runs e (fun x => f x c)) :
    HasColumns e f := by
  apply (Runs.mapConst (f := f) (List.finRange k) (fun c _ => h c)).congr
  intro x
  apply List.ext_getElem (by simp)
  intro j hj hk
  simp

theorem Runs.priceWidth (h : Runs e p) (t : ℕ) :
    Runs e (fun x => width t (p x)) :=
  (Runs.const (Position.unit 930)).mul ((Runs.const (Z t)).mul h)

theorem Runs.priceStart (h : Runs e p) (c : Cell t) :
    Runs e (fun x => start (p x) c) :=
  ((Runs.const margin).mul h).add ((Runs.const (c.val:ℚ)).mul (h.priceWidth t))

theorem Runs.priceStop (h : Runs e p) (c : Cell t) :
    Runs e (fun x => stop (p x) c) :=
  (h.priceStart c).add (h.priceWidth t)

theorem HasInput.priceLo (h : HasInput e D) (hq : Runs e p) (c : Price.Place t) :
    Runs e (fun x => Layer.lo (p x) t (D x).X.capacity c) :=
  (Runs.const (decide (c.1 = true))).branch (h.capacity.sub (hq.priceStop c.2)) (hq.priceStart c.2)

theorem HasSchedule.priceBoard (h : HasSchedule e D T) (hq : Runs e p) (t : ℕ) :
    HasBoard e D (fun x => Layer.board (T x) (p x) t) :=
  ⟨h.data,h.times,⟨size t,fun _ => rfl⟩,h.ids,h.first,h.last,
    fixedColumns (fun c => h.data.priceLo hq (Layer.index t c)),
    fixedColumns (fun _ => hq.priceWidth t)⟩

end SAP.Runtime
