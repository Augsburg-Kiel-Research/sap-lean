/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFramePay

@[expose] public section

/-! One round computes the positive residuals and pushes the pivot. -/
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

namespace HasFrame

theorem positive (h : HasFrame e D q) (hi : HasChoice e D i)
    (hm : ∀ x, i x ∈ (q x).live) : Choices e D (fun x => ((q x).take (i x)).live) := by
  let c := visitC e D (fun x => (q x).live)
  have hk : HasChoice c (fun u => D u.w) (fun u => i u.w) := hi.capture
  have ha : HasFrame c (fun u => D u.w) (fun u => q u.w) := h.capture
  refine HasSet.filter h.live _ ((Runs.const 0).lt (ha.residual hk
    (fun u => hm u.w) Choices.item ?_))
  exact fun u => (mem_ordered _ _ _).mp u.mem

theorem take (h : HasFrame e D q) (hi : HasChoice e D i)
    (hm : ∀ x, i x ∈ (q x).live) : HasFrame e D (fun x => (q x).take (i x)) := by
  let c := visitC e D (fun x => ((q x).take (i x)).live)
  have hk : HasChoice c (fun u => D u.w) (fun u => i u.w) := hi.capture
  have ha : HasFrame c (fun u => D u.w) (fun u => q u.w) := h.capture
  have hj : HasChoice c (fun u => D u.w) (fun u => u.item) := Choices.item
  refine Runs.pair (HasSet.image (h.positive hi hm) _
    (hj.pair (ha.residual hk (fun u => hm u.w) hj ?_))) (hi.cons h.snd)
  exact fun u => (mem_filter.mp ((mem_ordered _ _ _).mp u.mem)).1

theorem step (h : HasFrame e D q) : HasFrame e D (fun x => (q x).step) := by
  apply Runs.split (HasSet.nonempty h.live)
  · let Ω' := {x // (q x).live.Nonempty}
    have ha : HasFrame (fun x : Ω' => e x) (fun x => D x) (fun x => q x) :=
      h.reindex Subtype.val
    apply (ha.take (ha.live.pivot (fun x => x.property))
        (fun x => ((family (D x)).pivot_spec _ x.property).1)).congr
    intro x
    simp only [Frame.step,dite_eq_left x.property]
  · apply (h.reindex Subtype.val).congr
    intro x
    simp only [Frame.step,dite_eq_right x.property]

end HasFrame
end Low

end SAP.Runtime
