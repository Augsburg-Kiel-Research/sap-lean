/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeChoices

@[expose] public section

/-! Candidate generation, address selection and restoration. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open LocalRatio Windows
attribute [local instance 2100] Finset.decidableDforallFinset

variable {i j : ∀ x, Choice (D x)} {s : ∀ x, Finset (Choice (D x))}

theorem Jobs.candidates {t : ∀ x, Finset (D x).Label}
    {f g : ∀ x, (D x).Label → ℚ} (h : Jobs e D t) (hf : HasTab e D f) (hg : HasTab e D g) :
    Choices e D (fun x => Windows.candidates (D x).X (f x) (g x) (t x)) := by
  let l := fun x => ((t x) ×ˢ Windows.ends (D x).X (f x) (t x)).image toLex
  have hh : Choices e D l :=
    HasSet.image (HasSet.pairs h (h.ends hf)) _ HasSet.item
  let c := visitC e D l
  have hi : HasChoice c (fun u => D u.w) (fun u => u.item) := Choices.item
  have hv : HasTab c (fun u => D u.w) (fun u => f u.w) := hf.capture
  have hw : HasTab c (fun u => D u.w) (fun u => g u.w) := hg.capture
  refine HasSet.filter hh _ ?_
  unfold allowed
  exact ((hv.apply hi.job).le hi.lo).conj (hi.hi.le (hw.apply hi.job))

theorem Choices.address (h : Choices e D s) {t : ∀ x, (D x).Label}
    (ht : HasJob e D t) :
    Runs e (fun x => LocalRatio.address task (bottom (D x).X) (s x) (t x)) := by
  let c := visitC e D s
  have hi : HasChoice c (fun u => D u.w) (fun u => u.item) := Choices.item
  have hk : HasJob c (fun u => D u.w) (fun u => t u.w) := ht.capture
  have hh := HasSet.filter h (fun x i => task i = t x) (hi.job.eq hk)
  apply Runs.split (HasSet.nonempty hh)
  · apply (Choices.minimum (hh.reindex Subtype.val) (fun y => y.property)).lo.congr
    intro x
    unfold LocalRatio.address
    rw [dite_eq_left x.property]
    rfl
  · apply (Runs.const 0).congr
    intro x
    unfold LocalRatio.address
    rw [dite_eq_right x.property]

theorem Choices.output (h : Choices e D s) (hd : HasInput e D) :
    HasAnswer e D (fun x => LocalRatio.output task (bottom (D x).X) (s x)) := by
  apply answer hd (HasSet.image h _ Choices.item.job)
  exact hd.tab _ (Choices.address h.capture HasJobs.item)

theorem Choices.restore (h : Choices e D s) (hi : HasChoice e D i) :
    Choices e D (fun x => (family (D x)).restore (i x) (s x)) := by
  let c := visitC e D s
  have hk : HasChoice c (fun u => D u.w) (fun u => i u.w) := hi.capture
  have hp := HasSet.forallMem h (fun x j => ¬ (family (D x)).Conflict (i x) j)
    (hk.conflict Choices.item).compl
  apply (hp.branch (HasSet.insert h hi) h).congr
  intro x
  unfold Candidates.restore
  dsimp only
  split <;> rfl

end Low

end SAP.Runtime
