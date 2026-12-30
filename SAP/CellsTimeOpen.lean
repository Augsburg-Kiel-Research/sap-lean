/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeTokens
public import SAP.CellsTimeMatrix

@[expose] public section

/-! Mark labels determine cell permissions and the adjacent interval queries. -/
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

theorem HasToken.openAt (h : HasToken e D j) (hd : HasInput e D) {p : Ω → Place}
    (hp : HasTinyPlace e p) :
    Runs e (fun x => decide (trial.right (p x).2 ≤ Layer.side (D x).X (j x) (p x).1)) := by
  have b := h.bottom hd
  exact hp.right.le (hp.fst.test.branch ((h.job.room hd).sub b) b)

theorem HasToken.permissions (h : HasToken e D j) (hd : HasInput e D)
    (hp : HasPalette e r a g) :
    HasColumns e (fun x c => decide (trial.right (Layer.index (r x) (a x) (g x) c).val.2 ≤
      Layer.side (D x).X (j x) (Layer.index (r x) (a x) (g x) c).val.1)) := by
  let v := fun x => List.finRange (palette (r x) (a x) (g x)).card
  let ctx := read v e (fun _ i => i.val)
  have hq : HasPalette ctx (fun u => r u.w) (fun u => a u.w) (fun u => g u.w) := hp.capture
  have hc : Runs ctx (fun u => u.item.val) := Runs.item _ _ _
  have hv := hq.get (c := fun u : Cursor v => u.item) hc
  have hj : HasToken ctx (fun u => D u.w) (fun u => j u.w) := h.capture
  apply hp.count.columns
  exact hj.openAt hd.capture hv

theorem HasSchedule.left (h : HasSchedule e D T) (hl : Runs e l) (hv : HasOptToken e D v) :
    Runs e (fun x => Layer.left (T x) (l x) (v x)) := by
  let c := read (fun x => (v x).toList) e (fun x => (D x).token)
  have hj : HasToken c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have hs : HasSchedule c (fun u => D u.w) (fun u => T u.w) := h.capture
  exact HasMaybe.elim hv hl (fun x j => (T x).last j.1 + 1)
    ((hs.last.apply hj.job).plus (.const 1))

theorem HasSchedule.right (h : HasSchedule e D T) (hu : Runs e u) (hv : HasOptToken e D v) :
    Runs e (fun x => Layer.right (T x) (u x) (v x)) := by
  let c := read (fun x => (v x).toList) e (fun x => (D x).token)
  have hj : HasToken c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have hs : HasSchedule c (fun u => D u.w) (fun u => T u.w) := h.capture
  exact HasMaybe.elim hv hu (fun x j => (T x).first j.1) (hs.first.apply hj.job)

theorem HasSchedule.credit (h : HasSchedule e D T) (ht : HasEntries e D H)
    (hl : Runs e l) (hu : Runs e u) (hv : HasOptToken e D v) (hw : HasOptToken e D w) :
    Runs e (fun x => (D x).X.value (H x (Layer.left (T x) (l x) (v x))
      (Layer.right (T x) (u x) (w x))).tasks) :=
  (ht.get (h.left hl hv) (h.right hu hw)).value h.data

end SAP.Runtime
