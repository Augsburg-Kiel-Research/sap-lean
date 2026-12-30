/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerOrdinary

@[expose] public section

/-!
Uncharged floor tasks switch between two intervals depending on nearby short explicit heights.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Layout
variable (U : Layout Q c) {i j k A B : ι}

theorem uncharged (hi : i ∈ Q.side Q.a) (hc : i ∉ Q.charged c) (hb : i ∉ Q.border c) :
    let w := Q.M U.G i
    (1-1/2^37)*Q.s i ≤ w ∧ (U.Free i Q.a (w/100) (w/50) ∨
      U.Free i Q.a ((1-3*κ)*w) ((1-2*κ)*w)) := by
  let w := Q.M U.G i
  have h₀ := (Data.boundsS (Data.side_in hi)).1
  have he : w ≤ Q.s i := Q.M_le _ _
  have gap (j : ι) (hj : j ∈ U.G) (hm : Q.X.Meet i j) :
      Q.h j < (1-8*κ)*Q.s i ∨ (1-1/2^37)*Q.s i ≤ Q.u j := by
    rcases Data.ordinary_gap hi hc hb (U.sub hj) with h|h
    · exact .inl h
    refine .inr ((Data.lower hi (U.floor_sub hj) hm).resolve_left (fun hu => ?_))
    unfold κ at h
    linarith only [h,hu,h₀]
  have low : (1-1/2^37)*Q.s i ≤ w := by
    rcases Q.M_witness U.G i with e|⟨A,j,⟨ha,hj,hm,hn,hp⟩,e⟩
    · exact (mul_le_of_le_one_left h₀.le (by norm_num)).trans_eq e.symm
    rcases gap j hj hn with h|h
    · have ht := hp.2
      unfold κ at h ht
      linarith only [h,ht,h₀,Data.s_upper ha hm]
    exact (h.trans (Data.u_le ha hp.1)).trans_eq e
  refine ⟨low,?_⟩
  by_cases hs : ∃ k ∈ U.G, Q.h k < (1-8*κ)*Q.s i ∧ Q.s i/2^16 ≤ Q.h k
  · obtain ⟨k,hk,h₁,h₂⟩ := hs
    right
    apply U.free_floor hi (by unfold κ; linarith only [Q.M_le U.G i,h₀])
    intro j hj hm
    rcases gap j hj hm with h|h
    · right
      unfold κ at h ⊢
      unfold edge
      change _ ≤ (1-3*(1/2^20))*w
      linarith only [h,low,h₀]
    · left
      rcases Data.exclude (U.sub hk) (U.sub hj) with hu|hu
      · unfold ρ at hu
        unfold κ
        change (1-2*(1/2^20))*w ≤ _
        linarith only [hu,h₂,he,h₀,U.fall_low hj]
      · unfold ρ at hu
        unfold κ at h₁
        linarith only [hu,h,h₁,h₀]
  · left
    apply U.free_floor hi (by unfold κ; linarith only [Q.M_le U.G i,h₀])
    intro j hj hm
    rcases gap j hj hm with h|h
    · have hh : Q.h j < Q.s i/2^16 := lt_of_not_ge (fun he => hs ⟨j,hj,h,he⟩)
      right
      unfold edge
      change _ ≤ w/100
      linarith only [hh,low,h₀]
    left
    change w/50 ≤ _
    linarith only [he,h₀,h,U.fall_low hj]

end Layout
end
end SAP.Quantitative.Owner
