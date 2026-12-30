/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CutEndpoints
public import SAP.PlacementLift

@[expose] public section

namespace SAP.Contact.Drawing
open Dissection Finset
variable {ι : Type} {X : Instance ι}

def inward (p : Place X) := min (center p) (X.capacity-center p)
def upper (p : Place X) := decide (X.capacity-center p ≤ center p)

theorem inward_floor (p : Place X) : height p ≤ 2*inward p := by
  have hh := ceiling p
  unfold top at hh
  unfold inward center
  rcases min_choice (bot p+height p/2) (X.capacity-(bot p+height p/2)) with h|h <;>
    rw [h] <;> linarith [floor p]

theorem narrow {p q : Place X} (h : (data X).ok p q) (hm : X.Meet p.val.1 q.val.1) :
    inward p + height p/2 ≤ X.capacity-height q := by
  have h₁ := ceiling q
  have h₂ := floor q
  have u : top p ≤ bot q ∨ top q ≤ bot p := h.2 hm
  unfold top at h₁ u
  rcases u with h'|h'
  · have l : inward p ≤ center p := min_le_left _ _
    unfold center at l
    linarith
  · have l : inward p ≤ X.capacity-center p := min_le_right _ _
    unfold center at l
    linarith

variable [Fintype ι] [DecidableEq ι] (P : Classes ι) (t : Finset (Place P.X))
def bands : Bands (Place P.X) where
  small := t.filter (fun p => p.val.1 ∈ P.small)
  side := upper
  time p := Time.body P.X p.val.1
  h := height
  ctr := inward
  τ := P.τ

structure Layout (L : List (Place P.X)) : Prop where
  legal : Legal (data P.X).ok t
  member : ∀ p ∈ t, p ∈ L
  clock : ∀ p ∈ t, ∃ k, p.val.2.2 = P.X.start k
  local_bound : ∀ p ∈ (bands P t).small,
    P.τ*(inward p+height p/2) ≤ height p ∧ inward p ≤ P.r
  witness : ∀ q ∈ (bands P t).small, ∀ j ∈ (bands P t).small,
    P.X.Active j.val.1 q.val.2.2 → (upper q = false → upper j = false) →
    P.τ*height j ≤ height q
  cases : ∀ p ∈ t, p.val.1 ∈ P.small ∨ P.d ≤ height p
  pos : 0 < P.τ
  unit : P.τ ≤ 1
  gap : 2*P.r < P.d

variable {P t} {L : List (Place P.X)} {p q : Place P.X}

theorem Layout.geometry (D : Layout P t L) : (bands P t).Geometry :=
  ⟨D.pos,D.unit,fun p _ => positive p,fun p _ => inward_floor p,
    fun p hp => (D.local_bound p hp).1⟩

theorem Layout.outer (D : Layout P t L) (hp : p ∈ (bands P t).small) : inward p ≤ P.r :=
  (D.local_bound p hp).2

end SAP.Contact.Drawing
