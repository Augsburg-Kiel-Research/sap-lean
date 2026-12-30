/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeOrder
public import SAP.QuantitativeLowComplete

@[expose] public section

/-! Computing task sets, rational endpoints and joined assignments. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

variable {s : ∀ x, Finset (D x).Label} {i : ∀ x, (D x).Label}
    {a b : ∀ x, Answer (D x).Label}

abbrev visit (e : Ω → R) (D : Ω → Source) (s : ∀ x, Finset (D x).Label) :=
  setRead s e (fun x => (D x).key)

theorem Jobs.item : HasJob (visit e D s) (fun u => D u.w) (fun u => u.item) := HasSet.item

theorem Jobs.has (h : Jobs e D s) (hi : HasJob e D i) :
    Runs e (fun x => decide (i x ∈ s x)) := HasSet.mem h hi

theorem Jobs.val (h : Jobs e D s) :
    Runs e (fun x => (D x).X.value (s x)) :=
  HasSet.sum h (fun x => (D x).X.profit) (Jobs.item.profit)

theorem Jobs.reals (h : Jobs e D s) (f : ∀ x, (D x).Label → ℚ)
    (k : Runs (visit e D s) (fun u => f u.w u.item)) :
    Rationals e (fun x => (s x).image (f x)) :=
  HasSet.image h f k

theorem ends (hd : HasInput e D) : Rationals e (fun x => Tile.ends (D x).X) := by
  have hs := allJobs hd
  have h₁ := hs.reals (fun x => (D x).X.start) Jobs.item.start
  have h₂ := hs.reals (fun x => (D x).X.stop) Jobs.item.stop
  exact HasSet.insert (HasSet.union h₁ h₂) (.const 0)

theorem small (hd : HasInput e D) (k : ℕ) :
    Jobs e D (fun x => Cutoff.smallInput (D x).X k) := by
  refine HasSet.filter (allJobs hd) _ ?_
  have h := (Runs.const (Cutoff.D k)).mul hd.capacity
  exact (h.capture.le Jobs.item.height).compl

theorem answer (hd : HasInput e D) (h : Jobs e D s)
    {f : ∀ x, (D x).Label → ℚ} (hf : HasTab e D f) :
    HasAnswer e D (fun x => ⟨s x,f x⟩) := by
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  let d := fun u : Cursor (fun x => (D x).ids) => D u.w
  have hi : HasJob c d (fun u => u.item) := HasJobs.item
  have hs : Jobs c d (fun u => s u.w) := h.capture
  have hg : HasTab c d (fun u => f u.w) := hf.capture
  exact hd.tab (fun x i => (decide (i ∈ s x), f x i)) ((hs.has hi).pair (hg.apply hi))

theorem join (hd : HasInput e D) (ha : HasAnswer e D a) (hb : HasAnswer e D b) :
    HasAnswer e D (fun x => Rows.join (a x) (b x)) := by
  apply hd.tab
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  let d := fun u : Cursor (fun x => (D x).ids) => D u.w
  have hi : HasJob c d (fun u => u.item) := HasJobs.item
  have h₁ : HasAnswer c d (fun u => a u.w) := ha.capture
  have h₂ : HasAnswer c d (fun u => b u.w) := hb.capture
  apply (((h₁.mark hi).disj (h₂.mark hi)).pair
    ((h₁.mark hi).branch (h₁.addr hi) (h₂.addr hi))).congr
  intro u
  simp [Rows.join]

theorem rows (hd : HasInput e D) (h : Jobs e D s)
    {t : ∀ x, Finset (D x).Label} (g : Jobs e D t) :
    HasAnswer e D (fun x => Tile.rows (D x).X (s x) (t x)) := by
  refine answer hd h (f := fun x i => if i ∈ t x then 0 else
    (D x).X.capacity - (D x).X.height i) (hd.tab _ ?_)
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  let d := fun u : Cursor (fun x => (D x).ids) => D u.w
  have hi : HasJob c d (fun u => u.item) := HasJobs.item
  have ht : Jobs c d (fun u => t u.w) := g.capture
  exact (ht.has hi).branch (.const 0) (hd.capacity.capture.sub hi.height)

end Low

end SAP.Runtime
