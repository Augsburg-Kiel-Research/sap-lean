/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeOpen
public import SAP.CellsPositionStore

@[expose] public section

/-! Split choices on the finer position grid, with both ordinary and reflected heights. -/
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

def Source.positionToken (D : Source) : Layer.Mark D.Label ↪ Job × ℕ where
  toFun j := (D.job j.1,j.2.val)
  inj' _ _ h := Prod.ext (D.job_inj (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)

abbrev HasPositionToken (e : Ω → R) (D : Ω → Source) (j : ∀ x, Layer.Mark (D x).Label) :=
  Runs e (fun x => (D x).positionToken (j x))

abbrev HasPositionTokens (e : Ω → R) (D : Ω → Source) (js : ∀ x, List (Layer.Mark (D x).Label)) :=
  Scan e js (fun x => (D x).positionToken)

abbrev HasOptPositionToken (e : Ω → R) (D : Ω → Source) (v : ∀ x, Option (Layer.Mark (D x).Label)) :=
  HasMaybe e (fun x => (D x).positionToken) v

theorem HasSchedule.positionTokens (h : HasSchedule e D T) :
    HasPositionTokens e D (fun x => (T x).ids.product (List.finRange (2*Position.grid.n+1))) := by
  let c := read (fun x => (T x).ids) e (fun x => (D x).job)
  have hc : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  unfold List.product
  apply Scan.bind h.ids
  apply Scan.mapTo ((Runs.const (2*Position.grid.n+1)).finRange)
  exact hc.capture.pair (Runs.item _ _ _)

theorem HasPositionToken.job (h : HasPositionToken e D j) :
    HasJob e D (fun x => (j x).1) := h.fst

theorem HasPositionToken.step (h : HasPositionToken e D j) (hd : HasInput e D) :
    Runs e (fun x => Position.grid.γ * Tiny.Layer.room (D x).X (j x).1 / 2) :=
  ((Runs.const Position.grid.γ).mul (h.job.room hd)).div (.const 2)

theorem HasPositionToken.bottom (h : HasPositionToken e D j) (hd : HasInput e D) :
    Runs e (fun x => Layer.bottom (D x).X (j x)) :=
  h.snd.cast.mul (h.step hd)

theorem HasPositionToken.offered (h : HasPositionToken e D j) (hd : HasInput e D) :
    Runs e (fun x => decide (Position.grid.offered (Tiny.Layer.room (D x).X (j x).1) (j x).2)) :=
  ((h.step hd).le (h.bottom hd)).conj ((h.step hd).le ((h.job.room hd).sub (h.bottom hd)))

theorem HasPositionToken.fits (h : HasPositionToken e D j) (ht : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) (hl : Runs e l) (hu : Runs e u) :
    Runs e (fun x => decide (Layer.fits (T x) (r x) (a x) (g x) (l x) (u x) (j x))) := by
  have room := h.job.room ht.data
  exact (ht.contained hl hu h.job).conj (((Runs.const 0).lt room).conj ((room.le hr).conj
    ((((room.level.divZ (.const 256) (fun _ => by decide)).group ha).equal hg).conj (h.offered ht.data))))

theorem HasPositionToken.item (h : HasPositionToken e D j) (hd : HasInput e D) :
    HasAnswer e D (fun x => Layer.item (D x).X (j x)) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have ht : HasJob c (fun u => D u.w) (fun u => (j u.w).1) := h.job.capture
  unfold HasAnswer Source.answer
  apply hd.tab
  apply ((hi.eq ht).pair (h.bottom hd).capture).congr
  intro u
  simp [Layer.item]

theorem HasPositionToken.side (h : HasPositionToken e D j) (hd : HasInput e D)
    {b : Ω → Bool} (hb : Runs e b) :
    Runs e (fun x => Layer.side (D x).X (j x) (b x)) :=
  hb.test.branch ((h.job.room hd).sub (h.bottom hd)) (h.bottom hd)

theorem HasSchedule.positionLeft (h : HasSchedule e D T) (hl : Runs e l) (hv : HasOptPositionToken e D v) :
    Runs e (fun x => Layer.left (T x) (l x) (v x)) := by
  let c := read (fun x => (v x).toList) e (fun x => (D x).positionToken)
  have hj : HasPositionToken c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have hs : HasSchedule c (fun u => D u.w) (fun u => T u.w) := h.capture
  exact HasMaybe.elim hv hl (fun x j => (T x).last j.1 + 1)
    ((hs.last.apply hj.job).plus (.const 1))

theorem HasSchedule.positionRight (h : HasSchedule e D T) (hu : Runs e u) (hv : HasOptPositionToken e D v) :
    Runs e (fun x => Layer.right (T x) (u x) (v x)) := by
  let c := read (fun x => (v x).toList) e (fun x => (D x).positionToken)
  have hj : HasPositionToken c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have hs : HasSchedule c (fun u => D u.w) (fun u => T u.w) := h.capture
  exact HasMaybe.elim hv hu (fun x j => (T x).first j.1) (hs.first.apply hj.job)

theorem HasSchedule.positionCredit (h : HasSchedule e D T) (ht : HasEntries e D H)
    (hl : Runs e l) (hu : Runs e u) (hv : HasOptPositionToken e D v) (hw : HasOptPositionToken e D w) :
    Runs e (fun x => (D x).X.value (H x (Layer.left (T x) (l x) (v x))
      (Layer.right (T x) (u x) (w x))).tasks) :=
  (ht.get (h.positionLeft hl hv) (h.positionRight hu hw)).value h.data

end SAP.Runtime
