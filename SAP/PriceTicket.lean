/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceStore

@[expose] public section

namespace SAP.Quantitative.Price.Layer
open Cells Finset
open Position.Layer (Mark coord side bottom)
open Tiny.Layer (Table room contained)

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (r p : ℚ) (t : ℕ) (l u : ℕ) (H : Table ι) (js : List (Mark ι))

structure Ticket (i : ι) (z : ℚ) (v : Bundle t) : Prop where
  lower : start p v.2.1 ≤ coord X i z v.1
  upper : coord X i z v.1 + X.height i ≤ stop p v.2.2
  cell : ∃ c, index t c = (v.1,v.2.2) ∧ (program T r p t l u H).offered js i c

variable {T r p t l u H js} {i j : ι} {v w : Bundle t} {x y : ℚ}

theorem Ticket.frame (h : Ticket T r p t l u H js i x v) (hp : 0 < p) :
    margin*p ≤ coord X i x v.1 ∧ coord X i x v.1 + X.height i ≤ 4*K*p :=
  ⟨(interval hp _).1.trans h.lower,h.upper.trans (interval hp _).2⟩

theorem Ticket.bounds (h : Ticket T r p t l u H js i x v)
    (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity) :
    0 ≤ x ∧ x+X.height i ≤ X.capacity ∧ middle (margin*p) X i x := by
  obtain ⟨hl,hu⟩ := h.frame hp
  have hm := mul_pos mp hp
  have hn := mul_le_mul_of_nonneg_right (show margin ≤ 4*K by linarith only [msmall,kbig]) hp.le
  unfold middle
  cases he : v.1 <;> simp only [coord,he,Bool.false_eq_true,ite_true,ite_false] at hl hu <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem Ticket.separate (h : Ticket T r p t l u H js i x v)
    (h' : Ticket T r p t l u H js j y w) (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity)
    (he : v.1 = w.1 → stop p v.2.2 ≤ start p w.2.1 ∨ stop p w.2.2 ≤ start p v.2.1) :
    x + X.height i ≤ y ∨ y + X.height j ≤ x := by
  have h₁ := h.lower
  have h₂ := h.upper
  have h₃ := h'.lower
  have h₄ := h'.upper
  have h₅ := (h.frame hp).2
  have h₆ := (h'.frame hp).2
  cases ha : v.1 <;> cases hb : w.1 <;>
    simp only [coord,ha,hb,Bool.false_eq_true,ite_true,ite_false] at h₁ h₂ h₃ h₄ h₅ h₆ he <;>
    first | left; linarith | right; linarith |
      rcases he trivial with he|he <;> first | left; linarith | right; linarith

theorem Ticket.range (h : Ticket T r p t l u H js i x v) :
    contained T l u i ∧ r < room X i := by
  obtain ⟨_,_,hp,_,_⟩ := h.cell
  exact of_decide_eq_true hp

theorem Ticket.free (h : Ticket T r p t l u H js i x v)
    {W : Answer ι} (hs : Stack T p l u js W)
    (ho : (program T r p t l u H).ordered js) (hp : 0 < p) :
    i ∉ W.tasks ∧ ∀ j ∈ W.tasks, X.Meet i j →
      x + X.height i ≤ W.addr j ∨ W.addr j + X.height j ≤ x := by
  have hr := h.range.2
  obtain ⟨c,hc,_,⟨j,hj,hij⟩,hh⟩ := h.cell
  let M := program T r p t l u H
  constructor
  · intro hm
    rcases hs.kinds _ hm with ⟨q,hq,rfl,_⟩|⟨hn,_⟩
    · exact hr.not_ge (show fits T r p l u q from of_decide_eq_true (ho.1 q hq)).2.1
    · exact hn j hj ((M.hits_iff i j).mp hij)
  · intro z ht hm
    rcases hs.kinds _ ht with ⟨q,hq,rfl,hz⟩|⟨_,h₂,h₃⟩
    · have he : stop p (index t c).2 ≤ side X q (index t c).1 :=
        of_decide_eq_true (hh q hq ((M.hits_iff i q).mpr hm))
      rw [hc] at he
      have hh' := h.upper.trans he
      rw [hz]
      cases ha : v.1
      · rw [ha] at hh'; exact .inl hh'
      · right
        rw [ha] at hh'
        change X.capacity-x-X.height i+X.height i ≤ X.capacity-X.height q.1 - bottom X q at hh'
        linarith
    · have h₄ := (h.frame hp).2
      cases ha : v.1
      · rw [ha] at h₄; exact .inl (h₄.trans h₂)
      · right
        rw [ha] at h₄
        change X.capacity-x-X.height i+X.height i ≤ _ at h₄
        linarith

end SAP.Quantitative.Price.Layer
