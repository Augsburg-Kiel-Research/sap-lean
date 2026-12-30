/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterTag

@[expose] public section

/-! No multiple payment for a name, even if it is offered as both
an ordinary task and an additional one. -/
namespace SAP.Outer
open Contact Contact.Drawing Dissection

variable {ι : Type} {X : Instance ι} {p q : Place X} {L : List (Place X)}

theorem full_reaches (hp : p ∈ L) (hn : p.val.1 = q.val.1) :
    (full L p hp).Has (center q) := by
  have he : height p = height q := congrArg X.height hn
  refine ⟨(min_le_right _ _).trans ?_,le_trans ?_ (le_max_left _ _)⟩
  · unfold center
    linarith only [floor q,he]
  · have hh := Drawing.ceiling q
    unfold center
    unfold top at hh
    linarith only [hh,he]

theorem reaches_ceiling (hp : p ∈ L) (hk : 4*top p ≤ ceiling (height p)) :
    (extended L p hp).Has (ceiling (height p)/2) := by
  refine ⟨(middle hp).1.trans ?_,le_max_left _ _⟩
  unfold center
  unfold top at hk
  linarith only [hk,positive p,cap_pos (height p)]

variable [Fintype ι] [DecidableEq ι] (tag : ι ↪ Fin (Fintype.card ι)) (far : Bool)
    {i j : Copy X}

theorem ordinary (hi : i.1 ∈ L) (hj : j.1 ∈ L)
    (ht : Clocks L) (hn : i.1.val.1 = j.1.val.1) (hm : i.2 = false) :
    ¬Pane.Separate (label L tag far) i j := by
  intro h
  have hx := private_slot tag (ht _ hi)
  rw [hn] at hx
  apply h (time tag i.1) (center j.1)
  · right
    rw [(body_eq tag far hi (ht _ hi)).2,hm]
    exact ⟨single.mpr rfl,full_reaches hi hn⟩
  · left
    rw [(body_eq tag far hj (ht _ hj)).1]
    exact ⟨hx,middle hj⟩

theorem separated (ht : Clocks L) (mi : i ∈ pool L far) (mj : j ∈ pool L far)
    (hs : Pane.Separate (label L tag far) i j) : (data X).ok i j := by
  obtain ⟨hi,ha⟩ := member i |>.mp mi
  obtain ⟨hj,hb⟩ := member j |>.mp mj
  have bi := body_eq (i := i) tag far hi (ht _ hi)
  have bj := body_eq (i := j) tag far hj (ht _ hj)
  have clear (hm : X.Meet i.1.val.1 j.1.val.1) :
      top i.1 ≤ bot j.1 ∨ top j.1 ≤ bot i.1 := by
    by_contra! h
    obtain ⟨x,y,hx,hy⟩ := (conflict hi hj).mpr ⟨hm,h.2,h.1⟩
    exact hs x y (.inl (by rw [bi.1]; exact hx)) (.inl (by rw [bj.1]; exact hy))
  refine ⟨?_,clear⟩
  intro hn
  change i.1.val.1 = j.1.val.1 at hn
  cases h : i.2 with
  | false => exact ordinary tag far hi hj ht hn h hs
  | true =>
    cases h' : j.2 with
    | false => exact ordinary tag far hj hi ht hn.symm h' (fun x y b a => hs _ _ a b)
    | true =>
      have he : height i.1 = height j.1 := congrArg X.height hn
      specialize ha h
      specialize hb h'
      cases far with
      | false =>
        have hai : top i.1 < 2*height i.1 := of_decide_eq_true ha
        have hbj : top j.1 < 2*height j.1 := of_decide_eq_true hb
        have hm : X.Meet i.1.val.1 j.1.val.1 := by rw [hn]; exact ⟨X.valid _,X.valid _⟩
        rcases clear hm with hc|hc <;> unfold top at * <;>
          linarith only [hc,hai,hbj,he,floor i.1,floor j.1]
      | true =>
        simp only [admissible,ite_true,decide_eq_true_eq] at ha hb
        have te : time tag i.1 = time tag j.1 := by rw [time,time,ha.2.2,hb.2.2,hn]
        apply hs (time tag i.1) (ceiling (height i.1)/2)
        · right
          rw [bi.2,h]
          exact ⟨single.mpr rfl,reaches_ceiling hi ha.2.1⟩
        · right
          rw [bj.2,h',te,he]
          exact ⟨single.mpr rfl,reaches_ceiling hj hb.2.1⟩

end SAP.Outer
