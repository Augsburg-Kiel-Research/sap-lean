/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeStack
public import SAP.CostRoute

@[expose] public section

/-! Combining announcements with the appropriate stored gaps uses a zip, a fold and one trailing interval. -/
namespace SAP.Runtime
open Cells


open Tiny

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {H : ∀ x, Layer.Table (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}
    {j : ∀ x, Layer.Mark (D x).Label} {js : ∀ x, List (Layer.Mark (D x).Label)}
    {v w : ∀ x, Option (Layer.Mark (D x).Label)}

def preceding (D : Source) {m : ℕ} (T : Schedule D.X m) (l : ℕ) (js : List (Layer.Mark D.Label)) :=
  l :: js.map fun j => T.last j.1 + 1

theorem Source.weave (D : Source) {m : ℕ} (T : Schedule D.X m) (l u : ℕ)
    (H : Layer.Table D.Label) (p : Option (Layer.Mark D.Label)) (js : List (Layer.Mark D.Label)) :
    let ls := preceding D T (Layer.left T l p) js
    let row := (ls.zip js).map fun z => Layer.join (H z.1 (T.first z.2.1)) (Layer.item D.X z.2)
    row.foldr Layer.join (H (ls.reverse.headD 0) u) = Layer.weave T l u H p js := by
  induction js generalizing p with
  | nil => rfl
  | cons j js ih =>
    have he : (preceding D T (Layer.left T l p) (j::js)).reverse.headD 0 =
        (preceding D T (Layer.left T l (some j)) js).reverse.headD 0 := by
      simp only [preceding,Layer.left,List.map_cons,List.reverse_cons,Option.elim_some]
      cases (js.map fun j => T.last j.1 + 1).reverse <;> rfl
    dsimp only
    rw [he,Layer.weave]
    rw [show preceding D T (Layer.left T l p) (j::js) =
      Layer.left T l p :: preceding D T (Layer.left T l (some j)) js by rfl]
    dsimp only at ih
    rw [List.zip_cons_cons,List.map_cons,List.foldr_cons,Layer.join_assoc,ih]

theorem HasSchedule.weave (h : HasSchedule e D T) (ht : HasEntries e D H)
    (hl : Runs e l) (hu : Runs e u) (hs : HasTokens e D js) :
    HasAnswer e D (fun x => Layer.weave (T x) (l x) (u x) (H x) none (js x)) := by
  let L := fun x => preceding (D x) (T x) (l x) (js x)
  let c := read js e (fun x => (D x).token)
  have hc : HasSchedule c (fun u => D u.w) (fun u => T u.w) := h.capture
  have hj : HasToken c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have hv : Runs e L := hl.cons (Scan.map hs (fun x j => (T x).last j.1+1)
    ((hc.last.apply hj.job).plus (.const 1)))
  let z := fun x => (L x).zip (js x)
  let s := read z e (fun x p => (p.1,(D x).token p.2))
  have hd : HasSchedule s (fun u => D u.w) (fun u => T u.w) := h.capture
  have hh : HasEntries s (fun u => D u.w) (fun u => H u.w) := ht.capture
  have he : HasToken s (fun u => D u.w) (fun u => u.item.2) := (Runs.input s).snd.snd
  have hx := hh.get (l := fun u => u.item.1) (Runs.input s).snd.fst (hd.first.apply he.job)
  have hy : HasAnswers e D (fun x => (z x).map fun p =>
      Layer.join (H x p.1 ((T x).first p.2.1)) (Layer.item (D x).X p.2)) := by
    apply Scan.mapTo (Scan.zipPairs hv.records hs)
    exact hx.combine (he.item hd.data) hd.data
  apply (hy.stack h.data (ht.get (hv.reverse.headD (.const 0)) hu)).congr
  intro x
  exact congrArg (D x).answer ((D x).weave (T x) (l x) (u x) (H x) none (js x))

end SAP.Runtime
