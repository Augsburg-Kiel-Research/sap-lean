/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeExtrema
public import SAP.RuntimeSceneSpace

@[expose] public section

/-! Greedy placement inside prescribed intervals for the wide slabs. -/
namespace SAP.Runtime.Low
open Quantitative Quantitative.Trim Quantitative.Trim.Broad Finset
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source}
    {L U : ∀ x, (D x).Label → ℚ} {s : ∀ x, Finset (D x).Label}
    {a : ∀ x, Answer (D x).Label} {i : ∀ x, (D x).Label} {v : Ω → ℚ}

theorem Jobs.tallest (h : Jobs e D s) (hn : ∀ x, (s x).Nonempty) :
    HasJob e D (fun x => largest (D x).X (s x) (hn x)) := by
  apply ((h.sorted.maxRecord (fun x => (D x).X.height) HasJobs.item.height).getD
    (.const default)).congr
  intro x
  dsimp only [largest]
  cases he : ((s x).sort (· ≤ ·)).argmax (D x).X.height with
  | none =>
    have hh := List.argmax_eq_none.mp he
    obtain ⟨j,hj⟩ := hn x
    have := (Finset.mem_sort (· ≤ ·)).mpr hj
    simp [hh] at this
  | some _ => rfl

theorem Jobs.remove (h : Jobs e D s) (hi : HasJob e D i) :
    Jobs e D (fun x => (s x).erase (i x)) := by
  apply (HasSet.filter h (fun x j => j ≠ i x) (Jobs.item.eq hi.capture).compl).congr
  intro x
  apply congrArg (pack (D x).key)
  ext
  simp [and_comm]

attribute [local instance 2100] Finset.decidableDforallFinset

theorem clearTest (h : HasInput e D) (hl : HasTab e D L) (hu : HasTab e D U)
    (ha : HasAnswer e D a) (hi : HasJob e D i) (hv : Runs e v) :
    Runs e (fun x => decide (Broad.clear (D x).X (L x) (U x) (a x) (i x) (v x))) := by
  have ht := hv.add hi.height
  have hj : HasJob (visit e D (fun x => (a x).tasks)) (fun u => D u.w) (fun u => u.item) := Jobs.item
  have ha' : HasAnswer (visit e D (fun x => (a x).tasks)) (fun u => D u.w) (fun u => a u.w) :=
    ha.capture
  have hs := HasSet.forallMem (tasks ha h)
    (fun x j => (a x).addr j + (D x).X.height j ≤ v x ∨ v x + (D x).X.height (i x) ≤ (a x).addr j)
    ((((ha'.addr hj).add hj.height).le hv.capture).disj (ht.capture.le (ha'.addr hj)))
  apply Runs.asDecision _ (((hl.apply hi).le hv).conj ((ht.le (hu.apply hi)).conj hs))
  exact fun _ => Iff.rfl

theorem greedyChoices (h : HasInput e D) (hl : HasTab e D L) (hu : HasTab e D U)
    (ha : HasAnswer e D a) (hi : HasJob e D i) :
    Rationals e (fun x => Broad.choices (D x).X (L x) (U x) (a x) (i x)) := by
  have hj : HasJob (visit e D (fun x => (a x).tasks)) (fun u => D u.w) (fun u => u.item) := Jobs.item
  have ha' : HasAnswer (visit e D (fun x => (a x).tasks)) (fun u => D u.w) (fun u => a u.w) :=
    ha.capture
  apply HasSet.filter
  · exact HasSet.insert ((tasks ha h).reals _ ((ha'.addr hj).add hj.height)) (hl.apply hi)
  exact clearTest h.capture hl.capture hu.capture ha.capture hi.capture HasSet.item

theorem greedyPlace (h : HasInput e D) (ha : HasAnswer e D a)
    (hi : HasJob e D i) (hv : Runs e v) :
    HasAnswer e D (fun x => Broad.place (a x) (i x) (v x)) := by
  apply answer h (HasSet.insert (tasks ha h) hi)
  apply h.tab
  let c := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hj : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have ha' : HasAnswer c (fun u => D u.w) (fun u => a u.w) := ha.capture
  exact (hj.eq hi.capture).branch hv.capture (ha'.addr hj)

end SAP.Runtime.Low
