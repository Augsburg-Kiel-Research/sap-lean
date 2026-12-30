/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPriceItems

@[expose] public section

/-! A price layer uses the same mark and gap representation as the position trials. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative Quantitative.Price
open Quantitative.Price.Layer (size)
variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {p r : Ω → ℚ} {t : ℕ}
    {l u : Ω → ℕ} {H : ∀ x, Tiny.Layer.Table (D x).Label}

abbrev Source.priceSheet (D : Source) {m : ℕ} (T : Schedule D.X m)
    (r p : ℚ) (t l u : ℕ) (H : Tiny.Layer.Table D.Label) :
    BundleSheet (Job × ℕ) Reservation where
  D := D
  m := m
  k := size t
  B := Layer.board T p t
  J := Position.Layer.Mark D.Label
  name := D.positionToken
  M := Layer.program T r p t l u H
  α := Bundle t
  key := reservation t
  bundles := Layer.bundles p t D.X

theorem HasPositionToken.priceFits {j : ∀ x, Position.Layer.Mark (D x).Label}
    (h : HasPositionToken e D j) (ht : HasSchedule e D T)
    (hr : Runs e r) (hp : Runs e p) (hl : Runs e l) (hu : Runs e u) :
    Runs e (fun x => decide (Layer.fits (T x) (r x) (p x) (l x) (u x) (j x))) := by
  have ha := (Runs.const margin).mul hp
  have hb := (ha.le (h.side ht.data (.const false))).conj (ha.le (h.side ht.data (.const true)))
  apply ((ht.contained hl hu h.job).conj (((h.job.room ht.data).le hr).conj hb)).congr
  intro x
  simp [Layer.fits,Bool.forall_bool]

theorem HasSchedule.priceMarks (h : HasSchedule e D T) (hr : Runs e r)
    (hp : Runs e p) (t : ℕ) (hl : Runs e l) (hu : Runs e u) (ht : HasEntries e D H) :
    HasMarks e (fun x =>
      ((D x).priceSheet (T x) (r x) (p x) t (l x) (u x) (H x)).toMarkSheet) := by
  refine ⟨h.priceBoard hp t,h.positionTokens,?_,?_,?_⟩
  · intro Γ S _ q d he j hj
    have hc := h.base q he
    have hm : HasPositionToken d (fun x => D (q x)) j := hj
    have hq := hp.base (p := q) he
    refine ⟨hm.job,hm.priceFits hc (hr.base (p := q) he) hq
      (hl.base (p := q) he) (hu.base (p := q) he),?_,hm.job.profit⟩
    apply fixedColumns
    intro c
    exact (hq.priceStop (Layer.index t c).2).le (hm.side hc.data (.const (Layer.index t c).1))
  · intro Γ S _ q d he i hi
    have hc := h.base q he
    have hm : HasJob d (fun x => D (q x)) i := hi
    exact (hc.contained (hl.base (p := q) he) (hu.base (p := q) he) hm).conj
      ((hr.base (p := q) he).lt (hm.room hc.data))
  · intro Γ S _ q d he v w hv hw
    exact (h.base q he).positionCredit (v := v) (w := w) (ht.base q he)
      (hl.base (p := q) he) (hu.base (p := q) he) hv hw

theorem HasSchedule.priceBundles (h : HasSchedule e D T) (hr : Runs e r)
    (hp : Runs e p) (t : ℕ) (hl : Runs e l) (hu : Runs e u) (ht : HasEntries e D H) :
    HasBundles e (fun x => (D x).priceSheet (T x) (r x) (p x) t (l x) (u x) (H x)) := by
  refine ⟨h.priceMarks hr hp t hl hu ht,?_,?_⟩
  · intro Γ S _ q d he i hi
    have hm : HasJob d (fun x => D (q x)) i := hi
    exact hm.priceChoices (hp.base (p := q) he) t
  · intro Γ S _ q d he i _ a ha
    have hm : HasReservation d (t := t) a := ha
    exact fixedColumns (fun c => hm.uses (hp.base (p := q) he) (Layer.index t c))

end SAP.Runtime
