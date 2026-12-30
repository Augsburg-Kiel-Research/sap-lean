/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepNearest

@[expose] public section

/-! A single endpoint of the floor trace suffices. Extending an interval to this endpoint only adds slots with the same test as an existing overlap slot. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

def inside (T : Schedule X m) (l u : ℕ) (i : ι) := l ≤ T.first i ∧ T.last i ≤ u

def enters (T : Schedule X m) (l u : ℕ) (j : ι) :=
  T.first j ≤ u ∧ l ≤ T.last j ∧ (T.first j ≤ l ∨ u ≤ T.last j)

def anchor (T : Schedule X m) (l u : ℕ) (A j : ι) :=
  if T.first A ≤ l then max l (T.first j) else min u (T.last j)

variable {l u e : ℕ}

theorem anchor_in (hi : inside T l u i) (hj : X.Meet i j) :
    l ≤ anchor T l u A j ∧ anchor T l u A j ≤ u ∧ Here T j (anchor T l u A j) := by
  obtain ⟨hl,hu⟩ := (Path.Board.meet_iff T _ _).mpr hj
  have := T.length i
  have := T.length j
  unfold inside at hi
  unfold anchor Here
  split <;> omega

theorem anchor_hull (hi : inside T l u i) (ha : enters T l u A)
    (hia : X.Meet i A) (hij : X.Meet i j)
    (hl : min (T.first i) (anchor T l u A j) ≤ t) (hu : t ≤ max (T.last i) (anchor T l u A j))
    (ht : ¬Here T i t) : Here T A t ∧ Here T j t ∧
      ∃ s, Here T i s ∧ Here T A s ∧ Here T j s := by
  obtain ⟨h₁,h₂⟩ := (Path.Board.meet_iff T _ _).mpr hia
  obtain ⟨h₃,h₄⟩ := (Path.Board.meet_iff T _ _).mpr hij
  have := T.length i
  unfold inside at hi
  unfold enters at ha
  unfold anchor at hl hu
  unfold Here at ht ⊢
  by_cases hh : T.first A ≤ l
  · rw [ite_eq_left hh] at hl hu
    exact ⟨by omega,by omega,T.first i,by omega,by omega,by omega⟩
  rw [ite_eq_right hh] at hl hu
  exact ⟨by omega,by omega,T.last i,by omega,by omega,by omega⟩

theorem Physical.reply (h : L.Physical X R) (hs : L.Separate X) (hr : 0 ≤ R)
    (hA : A ∈ L.H) (hj : j ∈ L.F) (hi : inside T l u i) (ha : enters T l u A)
    (hia : X.Meet i A) (hij : X.Meet i j)
    {q : Reply} (hq : q.valid l u (anchor T l u A j) (L.Qualifier T R j)) :
    L.Qualifies X i j ↔ q.yes (min (T.first i) (anchor T l u A j))
      (max (T.last i) (anchor T l u A j)) := by
  have hh := anchor_in (A := A) hi hij
  rw [h.qualifies T,hq.hull (le_min hi.1 hh.1) (max_le hi.2 hh.2.1)
    (min_le_right _ _) (le_max_right _ _)]
  constructor
  · rintro ⟨s,h₁,h₂⟩
    exact ⟨s.val,(min_le_left _ _).trans h₁.1,h₁.2.trans (le_max_left _ _),h₂⟩
  rintro ⟨t,hl,hu,hq'⟩
  by_cases ht : Here T i t
  · exact ⟨⟨t,ht.2.trans_lt (T.ends _)⟩,ht,hq'⟩
  obtain ⟨ha',hj',s,h₁,h₂,h₃⟩ := anchor_hull hi ha hia hij hl hu ht
  have hd := (h.direct hs hr ⟨hA,ha'⟩ ⟨hj,hj'⟩).mp hq'
  exact ⟨⟨s,h₁.2.trans_lt (T.ends _)⟩,h₁,(h.direct hs hr ⟨hA,h₂⟩ ⟨hj,h₃⟩).mpr hd⟩

end Scene
end SAP.Quantitative.Saturation
