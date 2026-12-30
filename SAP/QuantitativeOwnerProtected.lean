/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerPaint

@[expose] public section

/-!
For each interior charge, excluding at most eight fixed other bins suffices. One attaining pair certifies the minimum and at most two other bins can contain an outside trace.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}
variable {a : ℕ}

theorem checkpoint (ha : a ∈ range mesh.N) (hi : i ∈ Q.side Q.a) (h : Inner a (Q.s i)) :
    ∃ W : Finset ℤ, W.card ≤ 6 ∧ bin a (Q.s i) ∉ W ∧
      ∀ c : Paint, c.a = a → c.flag (bin a (Q.s i)) → (∀ k ∈ W, ¬c.flag k) →
        Q.M (Q.selected c) i ≤ 2*Q.M Q.floor i := by
  by_cases he : Q.s i/2 ≤ Q.M Q.floor i
  · exact ⟨∅,by simp,by simp,fun c _ _ _ => by linarith only [he,Q.M_le (Q.selected c) i]⟩
  have hs := (boundsS (side_in hi)).1
  rcases Q.M_witness Q.floor i with h₀|⟨A,j,hp,eq⟩
  · linarith only [h₀,he,hs]
  obtain ⟨hA,hj,hm,hn,hp⟩ := hp
  obtain ⟨hl,hr⟩ := pair_height hi hj hA hm hn hp (eq.trans_lt (lt_of_not_ge he))
  have he' : bin a (Q.h j) = bin a (Q.s i) := by
    refine same_bin ha hs h ?_ ?_ <;> unfold κ at * <;> linarith only [hl,hr,hs]
  refine ⟨guard a (Q.u j),guard_size _ _,he' ▸ guard_outside (a := a)
    (Q.X.pos j) (ranges (propsF hj).1).2.2.2,?_⟩
  intro c hc h₁ h₂
  have hh : j ∈ Q.selected c := mem_filter.mpr
    ⟨hj,by rw [hc,he']; exact h₁,by rw [hc]; exact h₂⟩
  have hx := M_at (Q := Q) (i := i) (A := A) (j := j) (F := Q.selected c)
    ⟨hA,hh,hm,hn,hp⟩
  linarith only [hx,eq,M_pos (side_in hi) (Subset.refl Q.floor)]

theorem protected_bin (L : Line Q.X) (ha : a ∈ range mesh.N) (hi : i ∈ Q.side Q.a)
    (h : Inner a (Q.s i)) :
    ∃ W : Finset ℤ, W.card ≤ 8 ∧ bin a (Q.s i) ∉ W ∧
      ∀ c : Paint, c.a = a → c.flag (bin a (Q.s i)) → (∀ k ∈ W, ¬c.flag k) →
        i ∈ Q.easy c ∨ i ∈ Q.hard c := by
  obtain ⟨W,hw,hn,hg⟩ := checkpoint ha hi h
  let V := ((Q.danger i).image fun j => bin a (Q.h j)).erase (bin a (Q.s i))
  have hv : V.card ≤ 2 :=
    card_erase_le.trans (card_image_le.trans (danger_count L (side_in hi)))
  refine ⟨W ∪ V,(card_union_le _ _).trans (Nat.add_le_add hw hv),
    fun he => (mem_union.mp he).elim hn (notMem_erase _ _),?_⟩
  intro c hc h₁ h₂
  have hu := hg c hc h₁ (fun k hk => h₂ _ (mem_union_left _ hk))
  have h₃ : i ∈ Q.charged c := mem_filter.mpr ⟨hi,by rw [hc]; exact h₁⟩
  by_cases hh : Q.two (Q.selected c) i
  · refine .inr (mem_filter.mpr ⟨h₃,hh,?_⟩)
    intro j hj
    rw [hc]
    by_contra he
    have hh := hj.danger (Q.sub c) hu
    have hp := (mem_filter.mp hj.1).2.1
    rw [hc] at hp
    exact h₂ _ (mem_union_right _ (mem_erase.mpr ⟨he,mem_image_of_mem _ hh⟩)) hp
  · exact .inl (mem_filter.mpr ⟨h₃,hh⟩)

end Data
end
end SAP.Quantitative.Owner
