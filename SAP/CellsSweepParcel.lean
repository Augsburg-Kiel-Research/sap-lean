/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepPayment

@[expose] public section

/-! A row stores the selected frame sequence, nonexplicit placements and total profit. Its certificate applies to every compatible complete placement. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

structure Job {ι : Type} (X : Instance ι) (m : ℕ) where
  T : Schedule X m
  R : ℚ
  hr : 0 ≤ R
  hc : 2*R < X.capacity
  M : Menu ι
  narrow : 0 < M.κ ∧ M.κ ≤ 1/10
  side : Bool
  a : ℕ
  seed : ℕ → ℕ → Answer ι
  seed_ok : ∀ l v, X.Valid (seed l v) ∧ ∀ i ∈ (seed l v).tasks,
    l ≤ T.first i ∧ T.last i < v ∧ R ≤ (seed l v).addr i ∧ (seed l v).addr i + X.height i ≤ X.capacity-R

structure Parcel (ι : Type) where
  frame : ℕ → Frame ι
  answer : Answer ι
  credit : ℚ

variable [DecidableEq ι]
def Parcel.join (s : ℕ) (F G : Parcel ι) : Parcel ι :=
  ⟨fun t => if t < s then F.frame t else G.frame t,concat F.answer G.answer,F.credit + G.credit⟩

def Parcel.add (X : Instance ι) (F : Parcel ι) (b : Answer ι) : Parcel ι :=
  ⟨F.frame,concat F.answer b,F.credit + X.value b.tasks⟩

def Parcel.empty (ι : Type) : Parcel ι :=
  ⟨fun t => ⟨t,none,none,none,0,∅,∅⟩,Instance.skip,0⟩

abbrev startTime (p : Vertex ι) := p.2.1
abbrev running (p : Vertex ι) := p.2.2

structure FitsRow (D : Job X m) (x : ℚ) (l v : ℕ) (F : Parcel ι)
    (L : Scene ι) (w : ι → ℕ) : Prop where
  sample : Sample D.T D.R D.M L w
  side : L.a = D.side
  agree : ∀ t, l ≤ t → t < v → F.frame t = L.projection D.T D.R w x t

def Cart (D : Job X m) (x y : ℚ) (p b : Vertex ι) (F : Parcel ι) : Prop :=
  (startTime p = startTime b ∧ p.1 = b.1) ∨ (startTime p < startTime b ∧
    Panel D.T D.R D.M F.frame (startTime p) (startTime b-1) p.1 b.1 x y)

structure GoodRow (D : Job X m) (x y : ℚ) (g : ℤ) (p b : Vertex ι) (F : Parcel ι) : Prop where
  cart : Cart D x y p b F
  sound : ∀ L w, FitsRow D x (startTime p) (startTime b) F L w →
    L.Certified D.T D.R D.a g (startTime p) (startTime b) F.answer ∧
    F.credit = L.earnings X w (startTime p) (startTime b) + X.value F.answer.tasks


variable {D : Job X m} {p b r' : Vertex ι} {x y : ℚ} {F G : Parcel ι} {g : ℤ}

namespace Cart

theorem le (h : Cart D x y p b F) : startTime p ≤ startTime b :=
  h.elim (fun h => h.1.le) (fun h => h.1.le)

theorem panel (h : Cart D x y p b F) (hl : startTime p < startTime b) :
    Panel D.T D.R D.M F.frame (startTime p) (startTime b-1) p.1 b.1 x y :=
  (h.resolve_left fun he => hl.ne he.1).2

theorem trans (h : Cart D x y p b F) (h' : Cart D x y b r' G) :
    Cart D x y p r' (F.join (startTime b) G) := by
  let l := startTime p
  let s := startTime b
  let v := startTime r'
  let Q := F.join s G
  have hl : l ≤ s := h.le
  have hu : s ≤ v := h'.le
  have left (i) (hi : i < s) : Q.frame i = F.frame i := ite_eq_left hi
  have right (i) (hi : s ≤ i) : Q.frame i = G.frame i := ite_eq_right hi.not_gt
  by_cases hlt : l < v
  · have H (hs : l < s) := h.panel hs
    have H' (hs : s < v) := h'.panel hs
    have hm : v-1 < m := by
      rcases hu.eq_or_lt with he|he
      · rw [←he]; exact (H (by omega)).range.2
      exact (H' he).range.2
    have hh (i : ℕ) (hi : l ≤ i) (hj : i < v) : (Q.frame i).t = i ∧
        (Q.frame i).Valid D.T D.R D.M ∧ y ≤ (Q.frame i).slack ∧
        ∀ f ∈ (Q.frame i).floor, x ≤ X.height f.tag.id := by
      rcases lt_or_ge i s with he|he
      · rw [left _ he]
        have ha := H (hi.trans_lt he)
        have hh : i ≤ startTime b - 1 := Nat.le_sub_one_of_lt he
        exact ⟨ha.dated _ hi hh,ha.checked _ hi hh,ha.high _ hi hh,ha.large _ hi hh⟩
      rw [right _ he]
      have ha := H' (he.trans_lt hj)
      have hh := Nat.le_sub_one_of_lt hj
      exact ⟨ha.dated _ he hh,ha.checked _ he hh,ha.high _ he hh,ha.large _ he hh⟩
    change Cart D x y p r' Q
    refine .inr ⟨hlt,⟨fun i hi hj => (hh _ hi (by change i ≤ v-1 at hj; omega)).1,
      fun i hi hj => (hh _ hi (by change i ≤ v-1 at hj; omega)).2.1,?_⟩,
      ⟨Nat.le_sub_one_of_lt hlt,hm⟩,?_,?_,
      fun i hi hj => (hh _ hi (by change i ≤ v-1 at hj; omega)).2.2.1,
      fun i hi hj => (hh _ hi (by change i ≤ v-1 at hj; omega)).2.2.2⟩
    · intro i hi hj
      change l ≤ i at hi
      change i < v-1 at hj
      rcases lt_or_ge i s with he|he
      · rw [left _ he]
        rcases lt_or_ge (i+1) s with hs|hs
        · rw [left _ hs]
          exact (H (by omega)).link _ hi (show i < s-1 by omega)
        rw [right _ hs,show i+1 = s by omega,(H' (by omega)).start]
        rw [show i = s-1 by omega]
        exact (H (by omega)).stop
      rw [right _ he,right _ (by omega)]
      exact (H' (by omega)).link _ he hj
    · change (Q.frame l).src D.T = _
      rcases hl.eq_or_lt with he|he
      · have hb := (h.resolve_right fun h => h.1.ne he).2
        rw [he,right _ le_rfl,hb]
        exact (H' (by omega)).start
      rw [left _ he]
      exact (H he).start
    change (Q.frame (v-1)).dst D.T = _
    rcases hu.eq_or_lt with he|he
    · have hb := (h'.resolve_right fun h => h.1.ne he).2
      rw [←he,left _ (by omega),←hb]
      exact (H (by omega)).stop
    rw [right _ (by omega)]
    exact (H' he).stop
  left
  exact ⟨show l = v by omega,((h.resolve_right fun h => hlt (h.1.trans_le hu)).2).trans
    (h'.resolve_right fun h => hlt (hl.trans_lt h.1)).2⟩

end Cart

end Scene
end SAP.Quantitative.Saturation
