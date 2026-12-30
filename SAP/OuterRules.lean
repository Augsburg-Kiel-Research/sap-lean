/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterBill

@[expose] public section

/-! Geometric hypotheses on one retained comparison. The height bound on
an extra task at an ordinary private slot is only needed at that slot. -/
namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} {X : Instance ι}
def line (p : Place X) := 3 * ceiling (height p) / 4 + center p / 2
def ordinate (a : Bool) (p : Place X) := if a then line p else center p

def system [Fintype ι] (extra : Finset (Place X)) (far : Bool) : Bands (Place X) where
  small := if far then extra else ∅
  side _ := false
  time p := Time.body X p.val.1
  h := height
  ctr := line
  τ := 1/2^3207

variable [Fintype ι] [DecidableEq ι] (P : Classes ι) (s : Bool → Finset (Place P.X))
    (L : List (Place P.X)) (far : Bool)

def book (a : Bool) : Bands (Place P.X) :=
  if a then system (s true) far else bands P (s false)

structure Rules : Prop where
  old : Layout P (s false) L
  clock : Clocks L
  member : ∀ i ∈ s true, i ∈ L
  offer : ∀ i ∈ s true, admissible far i
  color : ∀ i ∈ s true, ∀ j ∈ s true, parity (height i) = parity (height j)
  legal : Legal (data P.X).ok (both s)
  witness : ∀ q ∈ (bands P (s false)).small, ∀ j ∈ (bands P (s false)).small,
    P.X.Active j.val.1 q.val.2.2 → P.τ*height j ≤ height q
  scale : ∀ q ∈ s false, ∀ i ∈ s true, P.X.Active i.val.1 q.val.2.2 →
    4*top i < height q
  narrow : ∀ j ∈ (bands P (s false)).small, ∀ i ∈ s true,
    P.X.Meet j.val.1 i.val.1 → top i ≤ bot j → far = true → ceiling (height i) < center j

variable {P s L far} {i j : Place P.X} {a b : Bool} (D : Rules P s L far)

include D
theorem Rules.mem (h : i ∈ s a) : i ∈ L := by
  cases a
  · exact D.old.member _ h
  · exact D.member _ h

theorem Rules.listed {t : Copy P.X} (ht : t ∈ both s) : t ∈ pool L far := by
  obtain ⟨i,a⟩ := t
  have h := (mem_both _ _ _).mp ht
  exact (Outer.member _).mpr ⟨D.mem h,fun he => D.offer _ (he ▸ h)⟩

theorem Rules.ok (hi : i ∈ s a) (hj : j ∈ s b) (hne : (i,a) ≠ (j,b)) :
    (Contact.data P.X).ok i j :=
  D.legal _ ((mem_both _ _ _).mpr hi) _ ((mem_both _ _ _).mpr hj) hne

theorem Rules.outer (h : far = true) (hi : i ∈ s true) :
    height i ≤ bot i ∧ 4 * top i ≤ ceiling (height i) ∧ i.val.2.2 = P.X.start i.val.1 := by
  have ho := D.offer _ hi
  rw [h] at ho
  exact of_decide_eq_true ho

end SAP.Outer
