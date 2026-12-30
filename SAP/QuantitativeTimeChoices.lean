/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeGrid
public import SAP.QuantitativeTimeRowBounds

@[expose] public section

/-! Computing labels, conflicts and the ordered pivot of a local-ratio step. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open LocalRatio Windows
attribute [local instance 2100] Finset.decidableDforallFinset

abbrev Choice (D : Source) := D.Label ×ₗ ℚ
abbrev ChoiceCode := Job × ℚ
def mark (D : Source) : Choice D ↪ ChoiceCode :=
  ⟨fun z => (D.key (task z),(ofLex z).2),by
    intro x y he
    exact ofLex.injective (Prod.ext (D.key.injective (congrArg Prod.fst he))
      ((congrArg (fun p : ChoiceCode => p.snd) he)))⟩
abbrev family (D : Source) := lists D.X task (bottom D.X)
abbrev HasChoice (e : Ω → R) (D : Ω → Source) (i : ∀ x, Choice (D x)) :=
  Runs e (fun x => mark (D x) (i x))
abbrev Choices (e : Ω → R) (D : Ω → Source) (s : ∀ x, Finset (Choice (D x))) :=
  HasSet e (fun x => mark (D x)) s
abbrev visitC (e : Ω → R) (D : Ω → Source) (s : ∀ x, Finset (Choice (D x))) :=
  setRead s e (fun x => mark (D x))

variable {i j : ∀ x, Choice (D x)} {s : ∀ x, Finset (Choice (D x))}

theorem Choices.item :
    HasChoice (visitC e D s) (fun u => D u.w) (fun u => u.item) := HasSet.item

theorem HasChoice.job (h : HasChoice e D i) : HasJob e D (fun x => task (i x)) := h.fst

theorem HasChoice.lo (h : HasChoice e D i) :
    Runs e (fun x => (family (D x)).lo (i x)) := h.snd.sub h.job.height

theorem HasChoice.hi (h : HasChoice e D i) :
    Runs e (fun x => (family (D x)).hi (i x)) := h.lo.add h.job.height

theorem HasChoice.conflict (h : HasChoice e D i) (k : HasChoice e D j) :
    Runs e (fun x => decide ((family (D x)).Conflict (i x) (j x))) := by
  unfold Candidates.Conflict Candidates.Cross
  exact (h.job.eq k.job).disj ((h.lo.lt k.hi).conj (k.lo.lt h.hi))

theorem HasChoice.le (h : HasChoice e D i) (k : HasChoice e D j) :
    Runs e (fun x => decide (i x ≤ j x)) := by
  apply ((h.job.index.ltN k.job.index).disj ((h.job.eq k.job).conj (h.snd.le k.snd))).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (Prod.Lex.toLex_le_toLex (x := ofLex (i x)) (y := ofLex (j x))).symm

theorem Choices.minimum (h : Choices e D s) (hn : ∀ x, (s x).Nonempty) :
    HasChoice e D (fun x => (s x).min' (hn x)) := by
  let c := visitC e D s
  have ht : Choices c (fun u => D u.w) (fun u => s u.w) := h.capture
  have hi : HasChoice c (fun u => D u.w) (fun u => u.item) := Choices.item
  let c' := visitC c (fun u => D u.w) (fun u => s u.w)
  have hk : HasChoice c' (fun u => D u.w.w) (fun u => u.w.item) := hi.capture
  have he := HasSet.filter h (fun x i => ∀ j ∈ s x, i ≤ j)
    (HasSet.forallMem ht _ (hk.le Choices.item))
  apply HasSet.only he (i := fun x => (s x).min' (hn x))
  · exact fun x => mem_filter.mpr ⟨min'_mem _ _,fun _ hj => min'_le _ _ hj⟩
  · intro x i hi
    obtain ⟨hm,hk⟩ := mem_filter.mp hi
    exact le_antisymm (hk _ (min'_mem _ _)) (min'_le _ _ hm)

theorem Choices.pivot (h : Choices e D s) (hn : ∀ x, (s x).Nonempty) :
    HasChoice e D (fun x => (family (D x)).pivot (s x) (hn x)) := by
  have hh : Rationals e (fun x => (s x).image (family (D x)).hi) :=
    HasSet.image h _ Choices.item.hi
  have hg := hh.minimum (fun x => (hn x).image _)
  unfold Candidates.pivot
  refine Choices.minimum (HasSet.filter h _ ?_) _
  exact Choices.item.hi.equal hg.capture

end Low

end SAP.Runtime
