/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionTokens
public import SAP.CellsTimeWeave
public import SAP.CellsTimeEntryBits

@[expose] public section

/-! Bit complexity of the weave step on the position grid. -/
namespace SAP.Runtime
open Cells


open Position

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {H : ∀ x, Tiny.Layer.Table (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}
    {j : ∀ x, Layer.Mark (D x).Label} {js : ∀ x, List (Layer.Mark (D x).Label)}
    {v w : ∀ x, Option (Layer.Mark (D x).Label)}

def precedingPosition (D : Source) {m : ℕ} (T : Schedule D.X m) (l : ℕ) (js : List (Layer.Mark D.Label)) :=
  l :: js.map fun j => T.last j.1 + 1

theorem Source.positionWeave (D : Source) {m : ℕ} (T : Schedule D.X m) (l u : ℕ)
    (H : Tiny.Layer.Table D.Label) (p : Option (Layer.Mark D.Label)) (js : List (Layer.Mark D.Label)) :
    let ls := precedingPosition D T (Layer.left T l p) js
    let row := (ls.zip js).map fun z => Tiny.Layer.join (H z.1 (T.first z.2.1)) (Layer.item D.X z.2)
    row.foldr Tiny.Layer.join (H (ls.reverse.headD 0) u) = Layer.weave T l u H p js := by
  induction js generalizing p with
  | nil => rfl
  | cons j js ih =>
    have he : (precedingPosition D T (Layer.left T l p) (j::js)).reverse.headD 0 =
        (precedingPosition D T (Layer.left T l (some j)) js).reverse.headD 0 := by
      simp only [precedingPosition,Layer.left,List.map_cons,List.reverse_cons,Option.elim_some]
      cases (js.map fun j => T.last j.1 + 1).reverse <;> rfl
    dsimp only
    rw [he,Layer.weave]
    rw [show precedingPosition D T (Layer.left T l p) (j::js) =
      Layer.left T l p :: precedingPosition D T (Layer.left T l (some j)) js by rfl]
    dsimp only at ih
    rw [List.zip_cons_cons,List.map_cons,List.foldr_cons,Tiny.Layer.join_assoc,ih]

theorem HasSchedule.positionWeave (h : HasSchedule e D T) (ht : HasEntries e D H)
    (hl : Runs e l) (hu : Runs e u) (hs : HasPositionTokens e D js) :
    HasAnswer e D (fun x => Layer.weave (T x) (l x) (u x) (H x) none (js x)) := by
  let L := fun x => precedingPosition (D x) (T x) (l x) (js x)
  let c := read js e (fun x => (D x).positionToken)
  have hc : HasSchedule c (fun u => D u.w) (fun u => T u.w) := h.capture
  have hj : HasPositionToken c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have hv : Runs e L := hl.cons (Scan.map hs (fun x j => (T x).last j.1+1)
    ((hc.last.apply hj.job).plus (.const 1)))
  let z := fun x => (L x).zip (js x)
  let s := read z e (fun x p => (p.1,(D x).positionToken p.2))
  have hd : HasSchedule s (fun u => D u.w) (fun u => T u.w) := h.capture
  have hh : HasEntries s (fun u => D u.w) (fun u => H u.w) := ht.capture
  have he : HasPositionToken s (fun u => D u.w) (fun u => u.item.2) := (Runs.input s).snd.snd
  have hx := hh.get (l := fun u => u.item.1) (Runs.input s).snd.fst (hd.first.apply he.job)
  have hy : HasAnswers e D (fun x => (z x).map fun p =>
      Tiny.Layer.join (H x p.1 ((T x).first p.2.1)) (Layer.item (D x).X p.2)) := by
    apply Scan.mapTo (Scan.zipPairs hv.records hs)
    exact hx.combine (he.item hd.data) hd.data
  apply (hy.stack h.data (ht.get (hv.reverse.headD (.const 0)) hu)).congr
  intro x
  exact congrArg (D x).answer ((D x).positionWeave (T x) (l x) (u x) (H x) none (js x))

namespace Source
variable (D : Source) {m : ℕ} (T : Schedule D.X m)

def positionArrivals :=
  (T.ids.product (List.finRange (2*Position.grid.n+1))).map (Layer.bottom D.X)

theorem positionArrival_bits (j : Layer.Mark D.Label) :
    bits (Layer.bottom D.X j) ≤ bits (D.positionArrivals T) :=
  bits_mem (List.mem_map_of_mem (List.mem_product.mpr ⟨T.all j.1,List.mem_finRange j.2⟩))


end Source

theorem HasSchedule.positionArrivals (h : HasSchedule e D T) :
    Runs e (fun x => (D x).positionArrivals (T x)) := by
  let c := read (fun x => (T x).ids.product (List.finRange (2*Position.grid.n+1))) e
    (fun x => (D x).positionToken)
  have hj : HasPositionToken c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  apply Scan.map h.positionTokens
  exact hj.bottom h.data.capture


open Position

namespace Source
variable (D : Source) {m : ℕ} (T : Schedule D.X m)
    {r : ℚ} {a s l u b c d : ℕ} {g : ℤ} {H : Tiny.Layer.Table D.Label}

theorem positionWeave_bits (hh : D.Small b H) (ha : bits (D.positionArrivals T) ≤ b)
    (v : Option (Layer.Mark D.Label)) (js : List (Layer.Mark D.Label)) (i : D.Label) :
    bits ((Layer.weave T l u H v js).addr i) ≤ b := by
  induction js generalizing v with
  | nil => exact hh _ _ _
  | cons j js ih =>
    rw [Layer.weave]
    simp only [Tiny.Layer.join,Cells.combine]
    split
    · exact hh _ _ _
    split
    · exact (D.positionArrival_bits T j).trans ha
    exact ih _


end Source

end SAP.Runtime
