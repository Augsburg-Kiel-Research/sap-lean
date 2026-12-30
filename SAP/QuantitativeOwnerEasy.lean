/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerUncharged

@[expose] public section

/-!
Free intervals for charged tasks that do not encounter both obstructions.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

def ε : ℚ := 49/100 * β

namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}
variable {c : Paint}

theorem clear_tall (hi : i ∈ Q.side Q.a) (hn : ¬∃ A, Q.blocks (Q.selected c) i A) :
    let w := Q.M (Q.selected c) i
    (basic Q c).Free i (!Q.a) (ε*w/4) (ε*w) ∨
    (κ*Q.s i ≤ w ∧ (basic Q c).Free i (!Q.a) (ε*κ*Q.s i/8) (ε*κ*Q.s i/4)) := by
  let w := Q.M (Q.selected c) i
  have hw : w ≤ Q.s i := Q.M_le _ _
  have hs := (boundsS (side_in hi)).1
  have hv (A : ι) (ha : A ∈ Q.H) (hm : Q.X.Meet i A) :
      ε*w ≤ (basic Q c).d*Q.v (basic Q c).G A := by
    have hu : β*w ≤ Q.v (Q.selected c) A := le_of_not_gt fun h => hn ⟨A,ha,hm,h⟩
    rw [ε,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℚ) ≤ 49/100)
  rcases le_total w (κ*Q.s i) with h|h
  · left
    apply Layout.free_ceiling
    intro A ha hm
    apply Layout.above_tall _ ha (hv _ ha hm)
    unfold ε β κ at *
    linarith only [h,hs,s_upper ha hm]
  right
  refine ⟨h,Layout.free_ceiling _ ?_⟩
  intro A ha hm
  have hh := hv A ha hm
  apply Layout.above_tall _ ha <;> unfold ε β κ at * <;>
    linarith only [h,hs,hh,s_upper ha hm]

theorem clear_explicit (hi : i ∈ Q.side Q.a)
    (hn : ¬∃ j, Q.threatens (Q.selected c) i j) :
    let w := Q.M (Q.selected c) i
    (basic Q c).Free i Q.a (ε*w/4) (ε*w) ∨
    (basic Q c).Free i Q.a (w/10) (w/5) := by
  let w := Q.M (Q.selected c) i
  have hw : w ≤ Q.s i := Q.M_le _ _
  have hs := (boundsS (side_in hi)).1
  have hp : 0 < w := M_pos (side_in hi) (Q.sub c)
  by_cases hh : ∀ j ∈ Q.selected c, Q.X.Meet i j →
      ε*w ≤ 49/100*Q.u j ∨ Layout.edge Q j ≤ ε*w/4
  · left
    apply (basic Q c).free_floor hi _ hh
    unfold ε β κ
    linarith only [hw,hs]
  push Not at hh
  obtain ⟨j,hj,hm,h₁,h₂⟩ := hh
  have hl : β*w > Q.u j := by unfold ε at h₁; linarith only [h₁]
  have hu : Q.h j < big*w :=
    lt_of_not_ge (fun h => hn ⟨j,hj,hm,h,hl⟩)
  right
  refine (basic Q c).free_floor hi ?_ ?_
  · change w/5 ≤ _
    unfold κ
    linarith only [hw,hs]
  intro k hk he
  change w/5 ≤ 49/100*Q.u k ∨ Layout.edge Q k ≤ w/10
  have hx : k ∈ Q.selected c := hk
  rcases lt_or_ge (Q.h k) (big*w) with h|h
  · right
    unfold big at h
    unfold Layout.edge
    linarith only [h,hp]
  left
  have hv : β*w ≤ Q.u k := le_of_not_gt (fun hu => hn ⟨k,hx,he,h,hu⟩)
  rcases exclude hj hx with ht|ht
  · unfold ρ at ht
    unfold Layout.edge ε β at h₂
    linarith only [h₂,ht,hp]
  · unfold ρ at ht
    unfold β at hv
    unfold big at hu
    linarith only [hu,hv,ht,hp]

end Data
end
end SAP.Quantitative.Owner
