/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeSeed

@[expose] public section

/-! Interval tables are lists of lists. Out-of-range requests return the empty packing. -/
namespace SAP.Runtime
open Cells


open Tiny

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {H : ∀ x, Layer.Table (D x).Label}
    {l u : Ω → ℕ}

def Source.matrix (D : Source) (m : ℕ) (H : Layer.Table D.Label) :=
  (Layer.matrix m H).map fun row => row.map D.answer

abbrev HasMatrix (e : Ω → R) (D : Ω → Source) (m : Ω → ℕ)
    (H : ∀ x, Layer.Table (D x).Label) :=
  Runs e (fun x => (D x).matrix (m x) (H x))

structure HasEntries (e : Ω → R) (D : Ω → Source) (H : ∀ x, Layer.Table (D x).Label) : Prop where
  query : ∀ {Γ : Type 1} {S : Type} [Code S] (p : Γ → Ω) {r : Γ → S},
    Runs r (fun x => e (p x)) →
    ∀ {l u : Γ → ℕ}, Runs r l → Runs r u →
      HasAnswer r (fun x => D (p x)) (fun x => H (p x) (l x) (u x))

theorem HasEntries.base (h : HasEntries e D H) (p : Γ → Ω) {r : Γ → S}
    (k : Runs r (fun x => e (p x))) :
    HasEntries r (fun x => D (p x)) (fun x => H (p x)) :=
  ⟨fun q _ hq _ _ hl hu => h.query (p ∘ q) (k.base (p := q) hq) hl hu⟩

theorem HasEntries.capture (h : HasEntries e D H) {I : Ω → Type} {v : ∀ x, List (I x)}
    {a : ∀ x, I x → A} :
    HasEntries (read v e a) (fun u => D u.w) (fun u => H u.w) :=
  h.base Cursor.w (Runs.input _).fst

theorem HasEntries.get (h : HasEntries e D H) (hl : Runs e l) (hu : Runs e u) :
    HasAnswer e D (fun x => H x (l x) (u x)) := h.query id (Runs.input _) hl hu

theorem HasEntries.matrix (h : HasEntries e D H) (hm : Runs e m) : HasMatrix e D m H := by
  let L := fun x => List.range (m x+1)
  let r := read L e (fun _ i => i)
  let s := read (fun v : Cursor L => L v.w) r (fun _ i => i)
  have ht : HasEntries s (fun v => D v.w.w) (fun v => H v.w.w) := h.capture.capture
  have hr : Runs r (fun v => v.item) := Runs.slot
  have hl := (hm.plus (.const 1)).range
  simp only [HasMatrix,Source.matrix,Layer.matrix,List.map_map,Function.comp_def]
  apply hl.select
  apply Runs.select hl.capture
  exact ht.get hr.capture Runs.slot

theorem Source.read_matrix (D : Source) (H : Layer.Table D.Label) (m l u : ℕ) :
    ((((D.matrix m H)[l]?).getD [])[u]?).getD (D.answer Instance.skip) =
      D.answer (Layer.cache m H l u) := by
  rw [Source.matrix,List.getElem?_map,Layer.cache]
  dsimp only
  cases (Layer.matrix m H)[l]? with
  | none => simp
  | some row =>
    simp only [Option.bind_some,Option.map_some,Option.getD_some,List.getElem?_map]
    cases row[u]? <;> rfl

theorem HasMatrix.cache (h : HasMatrix e D m H) (hd : HasInput e D) :
    HasEntries e D (fun x => Layer.cache (m x) (H x)) := by
  constructor
  intro Γ S _ p r hr l u hl hu
  have rows := h.base (p := p) hr
  apply ((((rows.atIndex hl).getD (.const [])).atIndex hu).getD
    (hd.skip.base (p := p) hr)).congr
  intro x
  exact (D (p x)).read_matrix _ _ _ _

theorem HasSchedule.seedEntries (h : HasSchedule e D T) (k : ℕ) :
    HasEntries e D (fun x => Quantitative.Cutoff.seed (D x).X k (D x).ids (D x).nodup
      (D x).all (T x)) := by
  constructor
  intro Γ S _ p r hr l u hl hu
  exact (h.base p hr).seed k hl hu

end SAP.Runtime
