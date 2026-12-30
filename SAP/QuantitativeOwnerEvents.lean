/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerAgreement

@[expose] public section

/-!
Requests and the intermediate scale between the two lifetime minima.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι]

structure Event (Q : Data ι) (c : Paint) where
  L : Line Q.X
  mark : ι → Prop

namespace Event
variable {Q : Data ι} {c : Paint} (E : Event Q c)

abbrev kept := Q.after E.L c E.mark
abbrev w (i : ι) := Q.M E.kept i
def target (i : ι) := min (E.w i) (24*Q.M (Q.selected c) i)

def Fall (i : ι) := i ∈ Q.hard c ∧ E.mark (Q.owner E.L (Q.origin c i))
def Rise (i : ι) := i ∈ Q.hard c ∧
  Q.Order (Q.selected c) E.L i (Q.origin c i) (Q.wall c i) ∧ E.mark (Q.wall c i) ∧
  ¬E.mark (Q.owner E.L (Q.origin c i))

def Large (i : ι) := E.w i < κ*Q.s i/3 ∧ E.w i/2^20 ≤ E.target i

theorem sub : E.kept ⊆ Q.selected c := Q.after_sub _ _ _
theorem floor : E.kept ⊆ Q.floor := E.sub.trans (Q.sub c)
theorem w_mono (i : ι) : Q.M (Q.selected c) i ≤ E.w i := Q.M_mono i E.sub

variable {E} {i j A : ι} {z : ℚ}

theorem bounds (E : Event Q c) (hi : i ∈ Q.S) :
    0 < E.target i ∧ Q.M (Q.selected c) i ≤ E.target i ∧ E.target i ≤ E.w i ∧
    E.target i ≤ 24*Q.M (Q.selected c) i := by
  have hp := Data.M_pos hi (Q.sub c)
  exact ⟨lt_min (hp.trans_le (E.w_mono i)) (by linarith only [hp]),
    le_min (E.w_mono i) (by linarith only [hp]),min_le_left _ _,min_le_right _ _⟩

theorem Large.region (h : E.Large i) (hi : i ∈ Q.hard c) (hl : z ≤ E.target i)
    (hu : E.target i ≤ 12*z) :
    Q.Region c (z/24) i (Q.origin c i) (Q.wall c i) := by
  have hc := Data.hard_case hi
  obtain ⟨hp,hb,hw,hm⟩ := E.bounds hc.small
  have hs := h.1
  unfold κ at hs
  exact ⟨hc,by unfold β; linarith only [hb,hp,hu],by linarith only [hl,hm],
    by linarith only [hl,hw,hs,hc.thick,hp]⟩

theorem Fall.deleted (h : E.Fall i) : Q.origin c i ∉ E.kept :=
  fun hj => (mem_filter.mp hj).2 h.2

theorem Fall.release (h : E.Fall i) (hj : j ∈ E.kept) (hm : Q.X.Meet i j)
    (hh : β*Q.M (Q.selected c) i ≤ Q.h j) : E.w i ≤ Q.u j :=
  (Data.hard_case h.1).floor_release E.L E.sub h.deleted hj hm hh

theorem Rise.survives (h : E.Rise i) : Q.origin c i ∈ E.kept :=
  mem_filter.mpr ⟨(Data.hard_case h.1).low.1,h.2.2.2⟩

theorem Rise.release (h : E.Rise i) (ha : A ∈ Q.H) (hm : Q.X.Meet i A) :
    min (E.w i) (κ*Q.s i/3) ≤ Q.v E.kept A :=
  (Data.hard_case h.1).ceiling_release h.2.1 h.survives h.2.2.1 ha hm

theorem Large.small (h : E.Large i) (hi : i ∈ Q.hard c) : E.w i < Q.s i := by
  have hh := h.1
  unfold κ at hh
  linarith only [hh,(Data.boundsS (Data.hard_case hi).small).1]

end Event
end
end SAP.Quantitative.Owner
