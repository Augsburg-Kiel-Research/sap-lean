/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFrame

@[expose] public section

/-! Reading the current residual weights, with polynomial input length even after many steps. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open LocalRatio Windows
attribute [local instance 2100] Finset.decidableDforallFinset

set_option synthInstance.maxSize 512
open SAP.Runtime.Low.Frame
variable {q : ∀ x, Frame (D x)}
variable {i j : ∀ x, Choice (D x)} {s : ∀ x, Finset (Choice (D x))}

abbrev HasFrame (e : Ω → R) (D : Ω → Source) (q : ∀ x, Frame (D x)) :=
  Runs e (fun x => (q x).record)

theorem Choices.start (h : Choices e D s) : HasFrame e D (fun x => start (s x)) := by
  refine Runs.pair (HasSet.image h (fun x i => (i,(D x).X.profit (task i))) ?_) (.const [])
  exact Choices.item.pair Choices.item.job.profit

namespace HasFrame

theorem graph (h : HasFrame e D q) :
    HasSet e (fun x => records (D x)) (fun x => (q x).graph) := h.fst

theorem live (h : HasFrame e D q) : Choices e D (fun x => (q x).live) := by
  apply (HasSet.image (b := fun x => mark (D x)) h.graph (fun _ => Prod.fst)
    HasSet.item.fst).congr
  intro x
  simp [Frame.graph,Finset.image_image,Function.comp_def]

theorem pay (h : HasFrame e D q) (hi : HasChoice e D i)
    (hm : ∀ x, i x ∈ (q x).live) : Runs e (fun x => (q x).pay (i x)) := by
  let c := setRead (fun x => (q x).graph) e (fun x => records (D x))
  have hk : HasChoice c (fun u => D u.w) (fun u => u.item.1) := HasSet.item.fst
  have ha : HasChoice c (fun u => D u.w) (fun u => i u.w) := hi.capture
  have ht := HasSet.filter h.graph (fun x z => mark (D x) z.1 = mark (D x) (i x))
    (hk.equal ha)
  suffices hh : Runs e (fun x => records (D x) (i x,(q x).pay (i x))) from hh.snd
  apply HasSet.only ht (i := fun x => (i x,(q x).pay (i x)))
  · intro x
    exact mem_filter.mpr ⟨Frame.graph_iff.mpr ⟨hm x,rfl⟩,rfl⟩
  · intro x z hz
    obtain ⟨ht,he⟩ := mem_filter.mp hz
    rcases z with ⟨z,r⟩
    obtain rfl : z = i x := (mark _).injective he
    rw [(Frame.graph_iff.mp ht).2]

theorem residual (h : HasFrame e D q)
    (hi : HasChoice e D i) (hm : ∀ x, i x ∈ (q x).live)
    (hj : HasChoice e D j) (hn : ∀ x, j x ∈ (q x).live) :
    Runs e (fun x => (family (D x)).residual (i x) (q x).pay (j x)) :=
  (h.pay hj hn).sub ((hi.conflict hj).branch (h.pay hi hm) (.const 0))

end HasFrame
end Low

end SAP.Runtime
