/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPriceStep
public import SAP.CostPriceCap

@[expose] public section

/-! Iterate on the reversed scale list. At each step the old matrix suffices to construct the next one. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative Quantitative.Price
open Quantitative.Price.Layer (size)
variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {p r : Ω → ℚ} {t : ℕ}
    {l u : Ω → ℕ} {H : ∀ x, Tiny.Layer.Table (D x).Label}

variable {k : Ω → ℤ} {ks : Ω → List ℤ}

theorem HasSchedule.priceNext (h : HasSchedule e D T) (hr : Runs e r)
    (V : Plan) (t : ℕ) (hk : Runs e k)
    (ht : HasMatrix e D m (fun x => Layer.build (T x) V (r x) t (H x) (ks x))) :
    HasMatrix e D m (fun x => Layer.build (T x) V (r x) t (H x) (k x :: ks x)) := by
  let ok := fun x => 2*(4*K*V.scale (k x)) ≤ (D x).X.capacity
  have hp := hk.priceScale V
  have ha := ht.entries h.data (fun x => (D x).priceFixed (T x) V (r x) t (H x) (ks x))
  have test : Runs e (fun x => decide (ok x)) :=
    ((Runs.const 2).mul ((Runs.const (4*K)).mul hp)).le h.data.capacity
  apply Runs.split test
  · let q : Subtype ok → Ω := Subtype.val
    have hc := h.base q (Runs.input _)
    have hh := hc.priceStep (hr.reindex q) (hp.reindex q) t (ha.base q (Runs.input _))
      (fun x => V.positive _) (fun x => x.property)
    apply (((hh.matrix hc.times).cache hc.data).matrix hc.times).congr
    intro x
    dsimp only
    rw [Layer.build,dite_eq_left x.property]
  · apply (ht.reindex Subtype.val).congr
    intro x
    dsimp only
    rw [Layer.build,dite_eq_right x.property]

theorem HasSchedule.priceBuild (h : HasSchedule e D T) (hr : Runs e r)
    (V : Plan) (t : ℕ) (hk : Runs e ks) (ht : HasEntries e D H) :
    HasEntries e D (fun x => Layer.build (T x) V (r x) t (H x) (ks x)) := by
  let L := fun x => (ks x).reverse
  let s := fun x (u : List ℤ) =>
    (D x).matrix (m x) (Layer.build (T x) V (r x) t (H x) u.reverse)
  let d := stepInput L e (fun _ z => z) s
  have step : Runs d (fun u => s u.w (u.seen ++ [u.item])) := by
    have hc : HasSchedule d (fun u => D u.w) (fun u => T u.w) := h.base Tick.w (Runs.input _).fst.fst
    have hj : Runs d (fun u => r u.w) := hr.base (p := Tick.w) (Runs.input _).fst.fst
    have hi : Runs d (fun u => u.item) := Runs.current
    apply (hc.priceNext hj V t hi (ks := fun u => u.seen.reverse) (H := fun u => H u.w)
      Runs.before).congr
    intro u
    simp [s]
  obtain ⟨c,b,rate⟩ := fill_rate
  have hp := ht.matrix h.times
  have hb := h.data.tableSize h.times (h.priceCap V t hp hk c b)
  have init : Runs e (fun x => s x []) := (hp.cache h.data).matrix h.times
  have hf : Runs e (fun x => s x (L x)) := by
    apply Scan.fold hk.reverse.records s init step hb.bound
    intro x u hu
    apply (D x).table_bits
    apply (D x).priceSmall (T x) V (r x) t (H x) (ks x) rate
    intro j hj
    exact List.mem_reverse.mp (hu.subset (List.mem_reverse.mp hj))
  apply HasMatrix.entries _ h.data (fun x => (D x).priceFixed (T x) V (r x) t (H x) (ks x))
  exact hf.congr fun x => by simp [L,s]

end SAP.Runtime
