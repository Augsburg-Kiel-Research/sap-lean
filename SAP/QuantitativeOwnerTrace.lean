/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerExpectation

@[expose] public section

/-!
An exterior witness entering from a fixed end determines at most one tall task or one sufficiently high floor task.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}

theorem stack (hA : A ∈ Q.H) (hj : j ∈ Q.floor) (hk : k ∈ Q.floor)
    (hjA : Q.X.Meet j A) (hkA : Q.X.Meet k A) (hne : j ≠ k) (hm : Q.X.Meet j k) :
    Q.h j + Q.h k ≤ Q.r A := by
  rcases le_total (Q.h j) (Q.h k) with hh|hh
  · have he := (shorter hj hk hne hm hh).trans (u_le hA hkA)
    linarith only [he]
  have he := (shorter hk hj hne.symm (Q.X.meet_symm hm) hh).trans (u_le hA hjA)
  linarith only [he]

structure PairAt (Q : Data ι) (F : Finset ι) (L : Line Q.X) (t : ℤ) (A j : ι) : Prop where
  tall : A ∈ Q.H
  small : j ∈ F
  pair : Q.Pair A j
  large : L.atTime A t
  floor : L.atTime j t

theorem PairAt.flip (h : Q.PairAt F L t A j) : Q.PairAt F L.rev (-t) A j :=
  ⟨h.tall,h.small,h.pair,h.large.flip,h.floor.flip⟩

theorem PairAt.up (h : Q.PairAt F L t A j) (hf : F ⊆ G) : Q.PairAt G L t A j :=
  ⟨h.tall,hf h.small,h.pair,h.large,h.floor⟩

theorem PairAt.bounds (h : Q.PairAt F L t A j) (hi : L.atTime i t) :
    Q.M F i ≤ Q.r A - Q.h j :=
  M_at ⟨h.tall,h.small,hi.meet h.large,hi.meet h.floor,h.pair⟩

theorem PairAt.other (h : Q.PairAt F L t A j) (hf : F ⊆ Q.floor)
    (hk : k ∈ Q.floor) (ht : L.atTime k t) (hh : Q.r A - Q.h j < Q.h k) : k = j := by
  by_contra hn
  have he := stack h.tall hk (hf h.small) (ht.meet h.large) h.pair.1 hn (ht.meet h.floor)
  linarith only [hh,he]

theorem PairAt.unique_floor (h : Q.PairAt F L t A j) (hf : F ⊆ Q.floor)
    (g : Q.PairAt F L t B k) : k = j := by
  have he := unique h.tall g.tall (h.large.meet g.large)
  subst B
  apply h.other hf (hf g.small) g.floor
  have hu := h.pair.2
  have hv := g.pair.2
  unfold κ at hu hv
  linarith only [hu,hv,(propsH h.tall).2.2.1]

def floorTrace (Q : Data ι) (F : Finset ι) (L : Line Q.X) (z : ℤ) (w : ℚ) (j : ι) :=
  L.atTime j z ∧ ∃ t A, t ≤ z ∧ Q.PairAt F L t A j ∧ Q.r A - Q.h j < w

def tallTrace (Q : Data ι) (F : Finset ι) (L : Line Q.X) (z : ℤ) (w : ℚ) (B : ι) :=
  L.atTime B z ∧ ∃ t k, t ≤ z ∧ Q.PairAt F L t B k ∧ Q.r B - Q.h k < w

variable {z : ℤ} {w v : ℚ}

theorem clash (hf : F ⊆ Q.floor)
    (hj : Q.floorTrace F L z w j) (hB : Q.tallTrace F L z v B)
    (hh : v ≤ Q.h j) :
    Q.PairAt F L z B j ∧ Q.r B - Q.h j < max w v := by
  obtain ⟨hj,t,A,ht,h₁,h₁'⟩ := hj
  obtain ⟨hB,u,k,hu,h₂,h₂'⟩ := hB
  rcases le_total u t with h|h
  · have he := unique h₁.tall h₂.tall (h₁.large.meet (h₂.large.interval hB h ht))
    subst A
    exact ⟨⟨h₁.tall,h₁.small,h₁.pair,hB,hj⟩,h₁'.trans_le (le_max_left _ _)⟩
  · have he := h₂.other hf (hf h₁.small) (h₁.floor.interval hj h hu) (h₂'.trans_le hh)
    subst k
    exact ⟨⟨h₂.tall,h₂.small,h₂.pair,hB,hj⟩,h₂'.trans_le (le_max_right _ _)⟩

end Data
end
end SAP.Quantitative.Owner
