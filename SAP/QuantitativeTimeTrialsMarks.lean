/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTrialsData

@[expose] public section

/-! The mark network on the augmented slot schedule. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 512
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {E : Ω → Type} [∀ x, DecidableEq (E x)] {a : ∀ x, E x ↪ A}
    {P : ∀ x, Slots.Trial (D x).Label (E x) (m x)} {n : Ω → ℤ}
    {u : ∀ x, Slots.Result (D x).Label (E x)}

abbrev marked {D : Source} {m : ℕ} {E : Type} [DecidableEq E] (T : Schedule D.X m)
    (a : E ↪ A) (P : Slots.Trial D.Label E m) (k : ℕ) (lo width : Fin k → ℚ) :
    MarkSheet A where
  D := D.expanded T
  m := m
  k := k
  B := Slots.Trial.cells T k lo width
  J := E
  name := a
  M := Slots.Trial.marks T P k

theorem HasTrial.marks (h : HasTrial e D T a P) (k : ℕ) {lo w : Ω → Fin k → ℚ}
    (hl : HasColumns e lo) (hw : HasColumns e w) :
    HasMarks e (fun x => marked (D := D x) (T x) (a x) (P x) k (lo x) (w x)) := by
  have ht := h.times.clock
  refine ⟨⟨ht.data,ht.times,⟨k,fun _ => rfl⟩,ht.ids,ht.first,ht.last,hl,hw⟩,
    h.choices,?_,?_,?_⟩
  · intro Γ B _ p z hz i hi
    have hg := h.times.base p hz
    obtain ⟨hp,ha,hr⟩ := h.info p hz hi
    exact ⟨hg.point (t := fun x => (P (p x)).time (i x)) hp,ha,
      (Runs.const k).columns _ (.const true),hr⟩
  · intro Γ B _ p z hz i hi
    let f := fun x => (Slots.Trial.marks (T x) (P x) k).permit
    have hf := h.times.expandTab f h.permit (h.times.times.columns _ (.const false))
    have hg : HasTab z (fun x => (D (p x)).expanded (T (p x))) (fun x => f (p x)) :=
      hf.base (p := p) hz
    exact hg.apply hi
  · intro Γ B _ p z hz i j hi hj
    exact h.gap p hz hi hj

end Low

end SAP.Runtime
