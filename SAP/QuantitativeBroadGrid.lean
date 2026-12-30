/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadCoupon

@[expose] public section

/-!
# Compatible subdivisions

In a set of one color, every cell of no greater width is equal
to the given cell, is disjoint from it, or belongs to one of the
three subintervals.
-/
namespace SAP.Quantitative.Trim.Broad.Cell
open Finset Tiny
variable {P Q : Cell} {m : ℤ}

def inRange (Q : Cell) (a b : ℚ) := a ≤ Q.l ∧ Q.r ≤ b

instance (Q : Cell) (a b : ℚ) : Decidable (Q.inRange a b) := by unfold inRange; infer_instance

theorem lr (Q : Cell) : Q.l < Q.r := Q.ls.trans (Q.st.trans Q.tr)

theorem divide (hn : P.n ≤ Q.n) (hm : m ≤ P.n) (hc : color m Q = color m P) :
    P = Q ∨ P.r ≤ Q.l ∨ Q.r ≤ P.l ∨ P.inRange Q.l Q.s ∨ P.inRange Q.s Q.t ∨
      P.inRange Q.t Q.r := by
  by_cases ha : P.r ≤ Q.l
  · exact Or.inr (Or.inl ha)
  by_cases hb : Q.r ≤ P.l
  · exact Or.inr (Or.inr (Or.inl hb))
  rcases hn.eq_or_lt with he|he
  · have hl : P.l = Q.l := by
      have hh := avoids (aligned hn hm hc)
      have hh' := avoids (aligned he.ge (hm.trans hn) hc.symm)
      exact le_antisymm (le_of_not_gt fun h => hh' ⟨h,lt_of_not_ge hb⟩)
        (le_of_not_gt fun h => hh ⟨h,lt_of_not_ge ha⟩)
    have hk : P.k = Q.k := by
      unfold l width at hl
      rw [he] at hl
      exact Int.cast_injective (α := ℚ)
        (mul_right_cancel₀ (positive Q.n).ne' (by linarith only [hl]))
    exact Or.inl (by cases P; cases Q; simp_all)
  obtain ⟨hl,hs,ht,hr⟩ := boundaries he hm hc
  have h₁ := le_of_not_gt fun h => hl ⟨h,lt_of_not_ge ha⟩
  have h₂ := le_of_not_gt fun h => hr ⟨lt_of_not_ge hb,h⟩
  refine Or.inr (Or.inr (Or.inr ?_))
  rcases le_or_gt P.r Q.s with h|h
  · exact Or.inl ⟨h₁,h⟩
  have hs' := le_of_not_gt fun h' => hs ⟨h',h⟩
  rcases le_or_gt P.r Q.t with h|h
  · exact Or.inr (Or.inl ⟨hs',h⟩)
  · exact Or.inr (Or.inr ⟨le_of_not_gt fun h' => ht ⟨h',h⟩,h₂⟩)

def palette : Finset (ℤ × ℤ) := (Ico 0 2) ×ˢ (Ico 0 9)

theorem count : palette.card = 18 := by norm_num [palette]

theorem colored (m : ℤ) (P : Cell) : color m P ∈ palette := by
  simp only [palette,color,mem_product,mem_Ico]
  omega

variable {ι : Type} (s : Finset ι) (loc : ι → Cell) (w : ι → ℚ)

theorem pick (hs : s.Nonempty) :
    ∃ m c, let u := s.filter (fun i => color m (loc i) = c)
      (∀ i ∈ s, m ≤ (loc i).n) ∧ s.sum w ≤ 18*u.sum w := by
  obtain ⟨i,hi,he⟩ := exists_min_image s (fun j => (loc j).n) hs
  let m := (loc i).n
  let f (c : ℤ × ℤ) := (s.filter (fun j => color m (loc j) = c)).sum w
  obtain ⟨c,_,hh⟩ := exists_max_image palette f ⟨_,colored m (loc i)⟩
  have ht := sum_le_sum (s := palette) hh
  rw [sum_const,nsmul_eq_mul,count] at ht
  have hu : palette.sum f = s.sum w := by
    unfold f
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by simp [colored]
  rw [hu] at ht
  norm_num at ht
  exact ⟨m,c,he,ht⟩

end SAP.Quantitative.Trim.Broad.Cell
