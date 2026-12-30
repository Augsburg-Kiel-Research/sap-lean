/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionStore

@[expose] public section

/-! A common address certificate for both explicit and fractional
placements. Its inward endpoint tests availability against every mark. -/
namespace SAP.Position.Layer
open Cells Finset
open Tiny.Layer (Table room contained)

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (r : ℚ) (a : ℕ) (g : ℤ) (A : Plan) (l u : ℕ) (H : Table ι)
    (js : List (Mark ι))

def coord (X : Instance ι) (i : ι) (z : ℚ) (b : Bool) :=
  if b then X.capacity-z-X.height i else z

structure Window (X : Instance ι) (i : ι) (z : ℚ) (b : Bool) (v : Span) : Prop where
  first : (b,v.1) ∈ palette r a g
  last : (b,v.2) ∈ palette r a g
  lower : A.bend (grid.left v.1) ≤ coord X i z b
  upper : coord X i z b + X.height i ≤ A.bend (grid.right v.2)

def Ticket (i : ι) (z : ℚ) (b : Bool) (v : Span) : Prop :=
  Window r a g A X i z b v ∧ ∃ c, (index r a g c).val = (b,v.2) ∧
    (program T r a g l u H).offered js i c

variable {T r a g A l u H js} {i j : ι} {b b' : Bool} {v w : Span} {x y : ℚ}

theorem Window.frame (h : Window r a g A X i x b v) :
    0 ≤ coord X i x b ∧ guard A r a g ≤ coord X i x b ∧
    coord X i x b + X.height i ≤ guard A r a (g+1) :=
  ⟨(A.nonneg (Ramp.left_nonneg v.1)).trans h.lower,
    (guards A h.first).1.trans h.lower,h.upper.trans (guards A h.last).2⟩

theorem Window.bounds (h : Window r a g A X i x b v) (hr : 2*r ≤ X.capacity) :
    0 ≤ x ∧ x+X.height i ≤ X.capacity ∧ middle A r a g X i x := by
  have hc := X.cap_pos
  obtain ⟨hp,hl,hu⟩ := h.frame
  have ha := guard_le A r a g
  have hb := guard_le A r a (g+1)
  unfold coord at *
  unfold middle
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem Window.separate (h : Window r a g A X i x b v) (h' : Window r a g A X j y b' w)
    (hr : 2*r ≤ X.capacity)
    (he : b = b' → grid.right v.2 ≤ grid.left w.1 ∨ grid.right w.2 ≤ grid.left v.1) :
    x + X.height i ≤ y ∨ y + X.height j ≤ x := by
  by_cases hb : b = b'
  · subst b'
    have h₁ := h.lower
    have h₂ := h.upper
    have h₃ := h'.lower
    have h₄ := h'.upper
    rcases he rfl with ha|ha <;> cases b <;>
      simp only [coord,Bool.false_eq_true,ite_true,ite_false] at * <;>
      first | left; linarith [A.mono.monotone ha] | right; linarith [A.mono.monotone ha]
  · have h₁ := h.frame.2.2.trans (guard_le _ _ _ _)
    have h₂ := h'.frame.2.2.trans (guard_le _ _ _ _)
    cases b <;> cases b' <;> simp only [coord,Bool.false_eq_true,ite_true,ite_false] at * <;>
      first | contradiction | left; linarith | right; linarith

theorem Ticket.range (h : Ticket T r a g A l u H js i x b v) :
    contained T l u i ∧ r < room X i := by
  obtain ⟨_,_,_,hp,_,_⟩ := h
  exact of_decide_eq_true hp

theorem Ticket.free (h : Ticket T r a g A l u H js i x b v)
    {W : Answer ι} (hs : Stack T r a g A l u js W)
    (ho : (program T r a g l u H).ordered js) :
    i ∉ W.tasks ∧ ∀ j ∈ W.tasks, X.Meet i j →
      x + X.height i ≤ W.addr j ∨ W.addr j + X.height j ≤ x := by
  have hr := h.range.2
  obtain ⟨hw,c,hc,_,⟨j,hj,hij⟩,hp⟩ := h
  let M := program T r a g l u H
  constructor
  · intro hm
    rcases hs.kinds _ hm with ⟨q,hq,rfl,_⟩|⟨hn,_⟩
    · exact hr.not_ge (show fits T r a g l u q from of_decide_eq_true (ho.1 q hq)).2.2.1
    · exact hn j hj ((M.hits_iff i j).mp hij)
  · intro t ht hm
    have h₁ := hw.upper
    rcases hs.kinds _ ht with ⟨q,hq,rfl,hz⟩|⟨_,h₂,h₃⟩
    · have h : grid.right (index r a g c).val.2 ≤ side X q (index r a g c).val.1 :=
        of_decide_eq_true (hp q hq ((M.hits_iff i q).mpr hm))
      rw [hc] at h
      have hh := h₁.trans ((A.ceiling ((Ramp.left_nonneg _).trans (Ramp.ordered v.2).le)).trans h)
      rw [hz]
      cases b
      · exact .inl hh
      · right
        change X.capacity-x-X.height i+X.height i ≤ room X q.1 - bottom X q at hh
        unfold room at hh
        linarith
    · have h₄ := hw.frame.2.2
      cases b
      · exact .inl (h₄.trans h₂)
      · right
        change X.capacity-x-X.height i+X.height i ≤ _ at h₄
        linarith

end SAP.Position.Layer
