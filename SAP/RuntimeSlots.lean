/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeFirst

@[expose] public section

/-! # Finite column tables and the timing of the cell board -/
namespace SAP.Runtime
open Cells


variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A] {e : Ω → R}
    {P : Ω → Sheet} {D : Ω → Source} {k : Ω → ℕ} {f : ∀ x, Fin (k x) → A}

abbrev HasColumns (e : Ω → R) {k : Ω → ℕ} (f : ∀ x, Fin (k x) → A) :=
  Runs e (fun x => List.ofFn (f x))

theorem Runs.columns (h : Runs e k) (f : ∀ x, Fin (k x) → A)
    (g : Runs (read (fun x => List.finRange (k x)) e (fun _ i => i.val))
      (fun u => f u.w u.item)) : HasColumns e f :=
  (Scan.map h.finRange f g).congr fun _ => by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp

theorem HasColumns.apply [Inhabited A] (h : HasColumns e f) {i : ∀ x, Fin (k x)}
    (g : Runs e (fun x => (i x).val)) : Runs e (fun x => f x (i x)) :=
  ((h.atIndex g).getD (.const default)).congr fun _ => by simp

structure HasSlots (e : Ω → R) (P : Ω → Sheet) : Prop extends HasSheet e P where
  times : Runs e (fun x => (P x).m)
  cols : Runs e (fun x => (P x).k)
  first : HasTab e (fun x => (P x).D) (fun x => (P x).B.T.first)
  last : HasTab e (fun x => (P x).D) (fun x => (P x).B.T.last)
  lo : HasColumns e (fun x => (P x).B.lo)
  width : HasColumns e (fun x => (P x).B.width)

theorem HasSlots.rebase (h : HasSlots e P) (p : Γ → Ω) {r : Γ → S}
    (k : Runs r (fun x => e (p x))) : HasSlots r (fun x => P (p x)) :=
  ⟨h.toHasSheet.rebase p k,h.times.base (p := p) k,h.cols.base (p := p) k,
    h.first.base (p := p) k,h.last.base (p := p) k,
    h.lo.base (p := p) k,h.width.base (p := p) k⟩

theorem HasSlots.capture (h : HasSlots e P) {I : Ω → Type} {l : ∀ x, List (I x)}
    {a : ∀ x, I x → A} :
    HasSlots (read l e a) (fun u => P u.w) :=
  h.rebase Cursor.w (Runs.input _).fst

theorem HasInput.firstSlots (h : HasInput e D) (k : ℕ) :
    HasSlots e (fun x => (D x).first k) := by
  refine ⟨h.first k,h.card,h.firstSize k,?_,?_,?_,?_⟩
  · apply h.tab
    exact HasInput.rank h.capture HasJobs.item.start
  · apply h.tab
    exact (HasInput.rank h.capture HasJobs.item.stop).subN (.const 1)
  · apply (h.firstSize k).columns
    exact (h.firstSide k).capture.add ((Runs.item (fun x => List.finRange (Quantitative.Cutoff.m (D x).X k)) e (fun _ i => i.val)).cast.mul
      (h.firstWidth k).capture)
  · apply (h.firstSize k).columns
    exact (h.firstWidth k).capture

end SAP.Runtime
