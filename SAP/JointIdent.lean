/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointLabel

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Contact Contact.Drawing Dissection
variable {X : Instance ι} {p q : Place X} {L : List (Place X)} (B r : ℚ)
    (w : ι → Bool) (d : Bool)

theorem reaches (hp : p ∈ L) (hn : p.val.1 = q.val.1)
    (hz : zone B r w p = true → zone B r w q = true)
    (hd : if zone B r w p && d then center p ≤ center q else center q ≤ center p) :
    (beam B r w d hp).Has (center q) := by
  have he : height p = height q := congrArg X.height hn
  cases h : zone B r w p with
  | false =>
    rw [beam,ite_eq_right (by simp [h])]
    split
    · exact Outer.full_reaches hp hn
    · have hle : center q ≤ center p := by simpa [h] using hd
      refine ⟨(min_le_right _ _).trans ?_,hle.trans (middle hp).2⟩
      unfold center
      linarith only [floor q,he]
  | true =>
    obtain ⟨_,hl,hu⟩ := (zone_iff B r w).mp (hz h)
    cases d
    · have hle : center q ≤ center p := by simpa [h] using hd
      rw [beam,ite_eq_left h,ite_eq_right (by decide : ¬ false = true)]
      refine ⟨(min_le_left _ _).trans ?_,hle.trans (middle hp).2⟩
      rw [he]
      unfold center
      linarith only [hl,positive q]
    · have hle : center p ≤ center q := by simpa [h] using hd
      rw [beam,ite_eq_left h,ite_eq_left rfl]
      refine ⟨(middle hp).1.trans hle,le_trans ?_ (le_max_left _ _)⟩
      unfold center
      unfold top at hu
      linarith only [hu,positive q]

theorem duplicate (hp : p ∈ L) (hq : q ∈ L) (hn : p.val.1 = q.val.1) :
    (beam B r w d hp).Has (center q) ∨ (beam B r w d hq).Has (center p) := by
  have white (i j : Place X) (hi : i ∈ L) (e : i.val.1 = j.val.1)
      (hz : zone B r w i = false) (hw : zone B r w j = true) :
      (beam B r w d hi).Has (center j) := by
    have H := (zone_iff B r w).mp hw
    rw [beam,ite_eq_right (by simp [hz]),ite_eq_left (e.symm ▸ H.1 : w i.val.1 = true)]
    exact Outer.full_reaches hi e
  by_cases eq : zone B r w p = zone B r w q
  · have H : (if zone B r w p && d then center p ≤ center q else center q ≤ center p) ∨
        (if zone B r w q && d then center q ≤ center p else center p ≤ center q) := by
      rw [eq]
      split <;> exact le_total _ _
    exact H.imp (reaches B r w d hp hn (fun e => eq.symm.trans e)) (reaches B r w d hq hn.symm (fun e => eq.trans e))
  cases h : zone B r w p <;> cases k : zone B r w q
  · exact (eq (h.trans k.symm)).elim
  · exact .inl (white _ _ hp hn h k)
  · exact .inr (white _ _ hq hn.symm k h)
  · exact (eq (h.trans k.symm)).elim

variable [Fintype ι] [DecidableEq ι] (tag : ι ↪ Fin (Fintype.card ι))

theorem separated (ht : Clocks L) (hp : p ∈ L) (hq : q ∈ L)
    (hs : Pane.Separate (label B r w d tag L) p q) : (data X).ok p q := by
  obtain ⟨bp,pp⟩ := body_eq B r w d tag hp (ht _ hp)
  obtain ⟨bq,pq⟩ := body_eq B r w d tag hq (ht _ hq)
  constructor
  · intro hn
    change p.val.1 = q.val.1 at hn
    rcases duplicate B r w d hp hq hn with h|h
    · have hx := private_slot tag (ht _ hp)
      rw [hn] at hx
      apply hs (time tag p) (center q)
      · right; rw [pp]; exact ⟨single.mpr rfl,h⟩
      · left; rw [bq]; exact ⟨hx,middle hq⟩
    · have hx := private_slot tag (ht _ hq)
      rw [← hn] at hx
      apply hs (time tag q) (center p)
      · left; rw [bp]; exact ⟨hx,middle hp⟩
      · right; rw [pq]; exact ⟨single.mpr rfl,h⟩
  · intro hm
    change top p ≤ bot q ∨ top q ≤ bot p
    by_contra! h
    obtain ⟨x,y,hx,hy⟩ := (conflict hp hq).mpr ⟨hm,h.2,h.1⟩
    exact hs x y (.inl (by rw [bp]; exact hx)) (.inl (by rw [bq]; exact hy))

end SAP.Joint
