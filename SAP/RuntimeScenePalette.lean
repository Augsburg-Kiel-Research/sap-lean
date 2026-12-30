/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneSurvey
public import SAP.CellsTimePalette
public import SAP.CellsTimeBound

@[expose] public section

/-! # Lexicographic enumeration of the eight-level sweep palette -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open Quantitative.Saturation.Palette
open Tiny (first)

@[instance_reducible] def sweepOrder : LinearOrder Cell :=
  let key : Cell → Lex (Bool × Lex mesh.Cell) := fun p => toLex (p.1,toLex p.2)
  LinearOrder.lift' key (by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    obtain ⟨rfl,h'⟩ := Prod.mk.inj (toLex.injective h)
    exact Prod.ext rfl (toLex.injective h'))

def sweepCells (a : ℕ) (g : ℤ) : List Cell :=
  [false,true].product ((consecutive (8*first a g-905) (8*first a (g+1)-2446)).product
    (List.finRange (mesh.n+1)))

def usedCells (r : ℚ) (a : ℕ) (g : ℤ) :=
  (sweepCells a g).filter fun p => decide (mesh.right p.2 ≤ r)

private theorem sorted_cells {α : Type} [LinearOrder α] (s : Finset α) (l : List α)
    (hp : l.Pairwise (· < ·)) (hm : ∀ i, i ∈ s ↔ i ∈ l) : s.sort = l :=
  s.sortedLT_sort.eq_of_mem_iff (List.sortedLT_iff_pairwise.mpr hp)
    (fun i => (Finset.mem_sort _).trans (hm i))

theorem sweepIndexList (r : ℚ) (a : ℕ) (g : ℤ) :
    (List.finRange (palette r a g).card).map (fun c => (Palette.index r a g c).val) =
      usedCells r a g := by
  let _ : LinearOrder Cell := sweepOrder
  change (List.finRange _).map ((palette r a g).orderEmbOfFin rfl) = _
  rw [Finset.listMap_orderEmbOfFin_finRange]
  refine @sorted_cells Cell sweepOrder _ _ ?_ ?_
  · apply List.Pairwise.filter
    have hb : [false,true].Pairwise (· < ·) := by simp
    have h := pairwiseProduct hb (pairwiseProduct
      (consecutive_sorted (8*first a g-905) (8*first a (g+1)-2446)).pairwise
      (List.sortedLT_finRange (mesh.n+1)).pairwise)
    apply h.imp
    intro i j h
    change Prod.Lex (· < ·) (· < ·) (i.1,toLex i.2) (j.1,toLex j.2)
    exact Prod.lex_iff.mpr (Prod.lex_iff.mp h)
  · rintro ⟨b,k,j⟩
    have hh := Finset.ext_iff.mp (consecutive_set (8*first a g-905) (8*first a (g+1)-2446)) k
    simp only [List.mem_toFinset] at hh
    cases b <;> simp [usedCells,sweepCells,member,levels,hh]

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {p : Ω → Cell} {c : ∀ x, Fin (palette (r x) (a x) (g x)).card}

abbrev SweepCode := Bool × ℤ × ℕ
def sweepCell (p : Cell) : SweepCode := (p.1,p.2.1,p.2.2.val)

abbrev HasSweepCell (e : Ω → R) (p : Ω → Cell) :=
  Runs e (fun x => sweepCell (p x))

theorem HasSweepCell.width (h : HasSweepCell e p) :
    Runs e (fun x => Palette.width (p x)) :=
  (Runs.const mesh.ratio).mul ((Runs.const mesh.γ).mul h.snd.fst.pow2)

theorem HasSweepCell.left (h : HasSweepCell e p) :
    Runs e (fun x => mesh.left (p x).2) :=
  ((Runs.const (1-3*mesh.γ)).mul h.snd.fst.pow2).add (h.snd.snd.cast.mul h.width)

theorem HasSweepCell.right (h : HasSweepCell e p) :
    Runs e (fun x => mesh.right (p x).2) :=
  h.left.add h.width

theorem HasSweepCell.lo (h : HasSweepCell e p) {C : Ω → ℚ} (hc : Runs e C) :
    Runs e (fun x => Palette.lo (C x) (p x)) :=
  h.fst.test.branch (hc.sub h.right) h.left

theorem Runs.sweepCells (ha : Runs e a) (hg : Runs e g) :
    Scan e (fun x => Runtime.sweepCells (a x) (g x)) (fun _ => sweepCell) := by
  have lower := ((hg.first ha).scaleZ (.const 8)).subZ (.const 905)
  have upper := (((hg.addZ (.const 1)).first ha).scaleZ (.const 8)).subZ (.const 2446)
  have rows := lower.consecutiveZ upper
  let v := fun x => consecutive (8*Tiny.first (a x) (g x)-905) (8*Tiny.first (a x) (g x+1)-2446)
  have hr : Scan e (fun x => (v x).product (List.finRange (mesh.n+1)))
      (fun _ p => (p.1,p.2.val)) := by
    unfold List.product
    apply Scan.bind rows.records
    apply Scan.mapTo ((Runs.const (mesh.n+1)).finRange)
    exact Runs.slot.capture.pair (Runs.item _ _ _)
  unfold Runtime.sweepCells List.product
  apply Scan.bind (Runs.const [false,true]).records
  apply Scan.mapTo hr.capture
  exact Runs.slot.capture.pair (Runs.item _ _ _)

abbrev HasScenePalette (e : Ω → R) (r : Ω → ℚ) (a : Ω → ℕ) (g : Ω → ℤ) :=
  Scan e (fun x => List.finRange (palette (r x) (a x) (g x)).card)
    (fun x c => sweepCell (Palette.index (r x) (a x) (g x) c).val)

theorem Runs.scenePalette (hr : Runs e r) (ha : Runs e a) (hg : Runs e g) :
    HasScenePalette e r a g := by
  let s := read (fun x => Runtime.sweepCells (a x) (g x)) e (fun _ => sweepCell)
  have hp : HasSweepCell s (fun u => u.item) := Runs.item _ _ _
  have hu := Scan.filter (ha.sweepCells hg) (fun x p => decide (mesh.right p.2 ≤ r x))
    (hp.right.le hr.capture)
  apply hu.congr
  intro x
  have he := congrArg (List.map sweepCell) (sweepIndexList (r x) (a x) (g x))
  rw [List.map_map] at he
  exact he.symm

theorem HasScenePalette.count (h : HasScenePalette e r a g) :
    Runs e (fun x => (palette (r x) (a x) (g x)).card) :=
  (Scan.count h).congr fun _ => List.length_finRange

theorem HasScenePalette.get (h : HasScenePalette e r a g) (hc : Runs e (fun x => (c x).val)) :
    HasSweepCell e (fun x => (Palette.index (r x) (a x) (g x) (c x)).val) := by
  apply ((h.atIndex hc).getD (.const default)).congr
  intro x
  simp

theorem HasSchedule.sceneBoard (h : HasSchedule e D T) (hp : HasScenePalette e r a g)
    (K : ℕ) (hk : ∀ x, (palette (r x) (a x) (g x)).card = K) :
    HasBoard e D (fun x => Palette.board (T x) (r x) (a x) (g x)) := by
  let v := fun x => List.finRange (palette (r x) (a x) (g x)).card
  let ctx := read v e (fun _ i => i.val)
  have hq : HasScenePalette ctx (fun u => r u.w) (fun u => a u.w) (fun u => g u.w) := hp.capture
  have hc : Runs ctx (fun u => u.item.val) := Runs.item _ _ _
  have hv := hq.get (c := fun u : Cursor v => u.item) hc
  refine ⟨h.data,h.times,⟨K,hk⟩,h.ids,h.first,h.last,?_,?_⟩
  · apply hp.count.columns
    exact hv.lo h.data.capacity.capture
  · apply hp.count.columns
    exact hv.width

end SAP.Runtime
