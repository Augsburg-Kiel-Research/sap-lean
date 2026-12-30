/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Disjoint

@[expose] public section

namespace SAP.Contact.Drawing
open Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι} {t : Finset (Place P.X)}
    {L : List (Place P.X)} {x : ℚ} {tag : ι ↪ Fin (Fintype.card ι)} {p q : Place P.X}

def sideSpan (C : ℚ) (a : Bool) (v : Span) : Span :=
  if a then ⟨C-v.hi,C-v.lo,sub_le_sub_left v.valid _⟩ else v

omit [Fintype ι] [DecidableEq ι] in
theorem switch {X : Instance ι} {p : Place X} {a : Bool} (h : upper p = a) (v : Span) :
    (sideSpan X.capacity a v).Has (inward p) ↔ v.Has (center p) := by
  cases a
  · have hh := le_of_not_ge (of_decide_eq_false h)
    simp [sideSpan,inward,min_eq_left hh]
  · have hh := of_decide_eq_true h
    simp only [sideSpan,ite_true,inward,min_eq_right hh,Span.Has]
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem Layout.spaced (D : Layout P t L) (hp : p ∈ t) (hq : q ∈ t)
    (lp : (Time.body P.X p.val.1).Has x) (lq : (Time.body P.X q.val.1).Has x)
    (ne : p ≠ q) : top p ≤ bot q ∨ top q ≤ bot p :=
  (D.legal p hp q hq ne).2 ((Time.meet P.X _ _).mp ⟨x,lp,lq⟩)

theorem Layout.apart (D : Layout P t L) (hp : p ∈ t) (hq : q ∈ t)
    (lp : (Time.body P.X p.val.1).Has x) (lq : (Time.body P.X q.val.1).Has x)
    (ne : p ≠ q) (side : upper p = upper q) : (bands P t).Apart p q := by
  have sp := D.spaced hp hq lp lq ne
  change inward p - height p/2 + height p ≤ inward q - height q/2 ∨
    inward q - height q/2 + height q ≤ inward p - height p/2
  unfold inward
  by_cases he : P.X.capacity-center p ≤ center p
  · have hq' := of_decide_eq_true ((side.symm.trans (decide_eq_true he)) :
      decide (P.X.capacity-center q ≤ center q) = true)
    rw [min_eq_right he,min_eq_right hq']
    unfold center
    unfold top at sp
    rcases sp with e|e
    · right; linarith
    · left; linarith
  · have hq' : ¬P.X.capacity-center q ≤ center q := fun h =>
      he (of_decide_eq_true (side.trans (decide_eq_true h)))
    rw [min_eq_left (le_of_not_ge he),min_eq_left (le_of_not_ge hq')]
    unfold center
    unfold top at sp
    rcases sp with e|e
    · left; linarith
    · right; linarith

variable {iso : Finset (Bands.Segment (Place P.X))} {v : Span}
def Safe (L : List (Place P.X)) (tag : ι ↪ Fin (Fintype.card ι))
    (iso : Finset (Bands.Segment (Place P.X))) (x : ℚ) (v : Span) :=
  ∀ e ∈ iso, ∀ y, v.Has y → ¬covers L tag x y e

theorem avoids (safe : Safe (P := P) L tag iso x v) (a : Bool) :
    (bands P t).avoids iso a x (sideSpan P.X.capacity a v) := by
  intro i T he h hx hv
  exact safe _ he _ ((switch h v).mp hv) ⟨hx,rfl⟩

theorem Layout.count_side (D : Layout P t L) (safe : Safe (P := P) L tag iso x v)
    (a : Bool) (s : Finset (Place P.X)) (hs : s ⊆ t)
    (live : ∀ i ∈ s, (Time.body P.X i.val.1).Has x)
    (small : ∀ i ∈ s, i.val.1 ∈ P.small) (side : ∀ i ∈ s, upper i = a)
    (paid : ∀ i ∈ s, (bands P t).pay i ⊆ iso) (ctr : ∀ i ∈ s, v.Has (center i)) :
    (s.card:ℚ) ≤ (4/P.τ^2)/P.τ := by
  apply Bands.count D.geometry (avoids safe a)
  · intro i hi
    exact ⟨mem_filter.mpr ⟨hs hi,small i hi⟩,side i hi,paid i hi,live i hi,
      (switch (side i hi) v).mpr (ctr i hi)⟩
  · intro i hi j hj ne
    exact D.apart (hs hi) (hs hj) (live i hi) (live j hj) ne
      ((side i hi).trans (side j hj).symm)

end SAP.Contact.Drawing
