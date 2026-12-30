/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerBridge

@[expose] public section

/-!
The largest simultaneous requests on a pair have separated scales, so the two increases cannot exhaust the pair slack.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Event
variable {E : Event Q c} {i j k A B : ι}

structure Floor (E : Event Q c) (k j : ι) : Prop where
  ask : E.Fall k
  significant : E.Large k
  meet : Q.X.Meet k j
  size : E.target k/200 ≤ Q.h j

structure Ceiling (E : Event Q c) (i A : ι) : Prop where
  ask : E.Rise i
  significant : E.Large i
  meet : Q.X.Meet i A

theorem Floor.bound (h : E.Floor k j) (hj : j ∈ E.kept) :
    E.target k ≤ Q.u j := by
  obtain ⟨hp,hb,hw,_⟩ := E.bounds (Data.hard_case h.ask.1).small
  apply hw.trans
  apply h.ask.release hj h.meet
  unfold β
  linarith only [hp,hb,h.size]

theorem Ceiling.bound (h : E.Ceiling i A) (ha : A ∈ Q.H) :
    E.target i ≤ Q.v E.kept A ∧ E.target i ≤ κ*Q.r A/3 := by
  have hw := (E.bounds (Data.hard_case h.ask.1).small).2.2.1
  have he := h.ask.release ha h.meet
  rw [min_eq_left h.significant.1.le] at he
  refine ⟨hw.trans he,hw.trans (h.significant.1.le.trans ?_)⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_left (Data.s_upper ha h.meet) (by norm_num [κ])

theorem incompatible (h : E.Ceiling i A) (g : E.Floor k j)
    (ha : A ∈ Q.H) (hj : j ∈ E.kept) (hp : Q.Pair A j) :
    E.target i < E.target k/12 ∨ E.target k < E.target i/12 := by
  by_contra! hclose
  let z := min (E.target i) (E.target k)
  have he : E.target i ≤ 12*z ∧ E.target k ≤ 12*z := by
    unfold z
    have hi := (E.bounds (Data.hard_case h.ask.1).small).1
    have hk := (E.bounds (Data.hard_case g.ask.1).small).1
    rcases min_choice (E.target i) (E.target k) with hh|hh <;>
      rw [hh] <;> constructor <;> linarith only [hi,hk,hclose.1,hclose.2]
  have hi := h.significant.region h.ask.1 (min_le_left _ _) he.1
  have hk := g.significant.region g.ask.1 (min_le_right _ _) he.2
  have hu : z/24 ≤ Q.u j := by
    have hl : z ≤ E.target k := min_le_right _ _
    linarith only [hl,g.bound hj,(E.bounds (Data.hard_case g.ask.1).small).1]
  have hl := hi.partner h.ask.2.1 h.ask.2.2.1 ha h.meet hj hp hu
  obtain ⟨t,hk',hj'⟩ := E.L.common g.meet
  have hc : Q.Links (Q.selected c) E.L (z/24) i k := by
    intro x y hx hy
    exact (hl x t hx hj').trans (Data.connect hk.highEnd hk' hy)
  have hh := (hi.same hk h.ask.2.1 (hi.order hk h.ask.2.1 hc) hc).1
  exact h.ask.2.2.2 (hh.symm ▸ g.ask.2)

theorem compatible (h : E.Ceiling i A) (g : E.Floor k j)
    (ha : A ∈ Q.H) (hj : j ∈ E.kept) (hp : Q.Pair A j) :
    92/100*E.target i + 92/100*E.target k ≤ Q.r A-Q.h j := by
  have hi := (h.bound ha).1.trans (Data.v_at hj hp)
  have hk := (g.bound hj).trans (Data.u_le ha hp.1)
  rcases incompatible h g ha hj hp with he|he <;>
    linarith only [he,hi,hk,(E.bounds (Data.hard_case h.ask.1).small).1]

end Event
end
end SAP.Quantitative.Owner
