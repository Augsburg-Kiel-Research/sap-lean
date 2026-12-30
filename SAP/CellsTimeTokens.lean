/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePalette
public import SAP.CellsTimeMark

@[expose] public section

/-! Testing marked job choices and their explicit placements on the second-comparison grid. -/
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

def Source.token (D : Source) : Layer.Mark D.Label ↪ Job × ℕ where
  toFun j := (D.job j.1,j.2.val)
  inj' _ _ h := Prod.ext (D.job_inj (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)

abbrev HasToken (e : Ω → R) (D : Ω → Source) (j : ∀ x, Layer.Mark (D x).Label) :=
  Runs e (fun x => (D x).token (j x))

abbrev HasTokens (e : Ω → R) (D : Ω → Source) (js : ∀ x, List (Layer.Mark (D x).Label)) :=
  Scan e js (fun x => (D x).token)

abbrev HasOptToken (e : Ω → R) (D : Ω → Source) (v : ∀ x, Option (Layer.Mark (D x).Label)) :=
  HasMaybe e (fun x => (D x).token) v

theorem HasSchedule.tokens (h : HasSchedule e D T) :
    HasTokens e D (fun x => (T x).ids.product (List.finRange (2*trial.n+1))) := by
  let c := read (fun x => (T x).ids) e (fun x => (D x).job)
  have hc : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  unfold List.product
  apply Scan.bind h.ids
  apply Scan.mapTo ((Runs.const (2*trial.n+1)).finRange)
  exact hc.capture.pair (Runs.item _ _ _)

theorem HasToken.job (h : HasToken e D j) :
    HasJob e D (fun x => (j x).1) := h.fst

theorem HasJob.room (hi : HasJob e D i) (hd : HasInput e D) :
    Runs e (fun x => Tiny.Layer.room (D x).X (i x)) :=
  hd.capacity.sub hi.height

theorem HasToken.step (h : HasToken e D j) (hd : HasInput e D) :
    Runs e (fun x => trial.γ * Layer.room (D x).X (j x).1 / 2) :=
  ((Runs.const trial.γ).mul (h.job.room hd)).div (.const 2)

theorem HasToken.bottom (h : HasToken e D j) (hd : HasInput e D) :
    Runs e (fun x => Layer.bottom (D x).X (j x)) :=
  h.snd.cast.mul (h.step hd)

theorem HasToken.offered (h : HasToken e D j) (hd : HasInput e D) :
    Runs e (fun x => decide (trial.offered (Layer.room (D x).X (j x).1) (j x).2)) :=
  ((h.step hd).le (h.bottom hd)).conj ((h.step hd).le ((h.job.room hd).sub (h.bottom hd)))

theorem HasToken.fits (h : HasToken e D j) (ht : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) (hl : Runs e l) (hu : Runs e u) :
    Runs e (fun x => decide (Layer.fits (T x) (r x) (a x) (g x) (l x) (u x) (j x))) := by
  have room := h.job.room ht.data
  exact (ht.contained hl hu h.job).conj (((Runs.const 0).lt room).conj ((room.le hr).conj
    (((room.level.group ha).equal hg).conj (h.offered ht.data))))

theorem HasToken.item (h : HasToken e D j) (hd : HasInput e D) :
    HasAnswer e D (fun x => Layer.item (D x).X (j x)) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have ht : HasJob c (fun u => D u.w) (fun u => (j u.w).1) := h.job.capture
  unfold HasAnswer Source.answer
  apply hd.tab
  apply ((hi.eq ht).pair (h.bottom hd).capture).congr
  intro u
  simp [Layer.item]

end SAP.Runtime
