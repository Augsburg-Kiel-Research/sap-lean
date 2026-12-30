/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerDemand

@[expose] public section

/-!
The two displacement rules share a common system of inequalities, with one additional constraint for every surviving pair.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}

def lid (δ s v : ℚ) := min (δ*v) (κ*s/3)

structure Layout (Q : Data ι) (c : Paint) where
  G : Finset ι
  d : ℚ
  rise : ι → ℚ
  fall : ι → ℚ
  sub : G ⊆ Q.selected c
  scale : 8/100 ≤ d ∧ d ≤ 49/100
  roof : ∀ A ∈ Q.H, lid d (Q.r A) (Q.v G A) ≤ rise A ∧ rise A ≤ Q.v G A ∧
    rise A ≤ κ*Q.r A/3
  floor : ∀ j ∈ G, d*Q.u j ≤ fall j ∧ fall j ≤ Q.u j
  pair : ∀ A ∈ Q.H, ∀ j ∈ G, Q.Pair A j → rise A + fall j ≤ Q.r A - Q.h j

def basic (Q : Data ι) (c : Paint) : Layout Q c where
  G := Q.selected c
  d := 49/100
  rise A := lid (49/100) (Q.r A) (Q.v (Q.selected c) A)
  fall j := 49/100 * Q.u j
  sub := Subset.refl _
  scale := by norm_num
  roof A hA := ⟨le_rfl,(min_le_left _ _).trans (mul_le_of_le_one_left
      (Data.v_nonneg (Q.sub c) hA) (by norm_num)),min_le_right _ _⟩
  floor _ hj := ⟨le_rfl,mul_le_of_le_one_left (Data.ranges (Data.propsF (Q.sub c hj)).1).2.2.1
    (by norm_num)⟩
  pair A ha j hj hp := by
    refine le_trans (add_le_add_left (min_le_left _ _) _) ?_
    have hl := Data.v_at hj hp
    have hr := Data.u_le ha hp.1
    linarith only [hl,hr,Data.v_nonneg (Q.sub c) ha]

namespace Event
variable (E : Event Q c)

def raises (A : ι) := insert (lid (8/100) (Q.r A) (Q.v E.kept A))
  (((Q.hard c).filter fun i => E.Ceiling i A).image fun i => 92/100*E.target i)

def rests (j : ι) := insert (8/100 * Q.u j)
  (((Q.hard c).filter fun k => E.Floor k j).image fun k => 92/100*E.target k)

def rise (A : ι) := (E.raises A).max' (insert_nonempty _ _)
def fall (j : ι) := (E.rests j).max' (insert_nonempty _ _)

theorem rise_cases (A : ι) : E.rise A = lid (8/100) (Q.r A) (Q.v E.kept A) ∨
    ∃ i, E.Ceiling i A ∧ 92/100*E.target i = E.rise A := by
  rcases mem_insert.mp (max'_mem (E.raises A) (insert_nonempty _ _)) with e|e
  · exact .inl e
  obtain ⟨i,hi,he⟩ := mem_image.mp e
  exact .inr ⟨i,(mem_filter.mp hi).2,he⟩

theorem fall_cases (j : ι) : E.fall j = 8/100 * Q.u j ∨
    ∃ k, E.Floor k j ∧ 92/100*E.target k = E.fall j := by
  rcases mem_insert.mp (max'_mem (E.rests j) (insert_nonempty _ _)) with e|e
  · exact .inl e
  obtain ⟨k,hk,he⟩ := mem_image.mp e
  exact .inr ⟨k,(mem_filter.mp hk).2,he⟩

theorem Ceiling.raised {E : Event Q c} {i A : ι} (h : E.Ceiling i A) :
    92/100*E.target i ≤ E.rise A :=
  le_max' (E.raises A) _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨h.ask.1,h⟩,rfl⟩))

theorem Floor.raised {E : Event Q c} {k j : ι} (h : E.Floor k j) :
    92/100*E.target k ≤ E.fall j :=
  le_max' (E.rests j) _ (mem_insert_of_mem (mem_image.mpr ⟨k,mem_filter.mpr ⟨h.ask.1,h⟩,rfl⟩))

def layout : Layout Q c where
  G := E.kept
  d := 8/100
  rise := E.rise
  fall := E.fall
  sub := E.sub
  scale := by norm_num
  roof A hA := by
    refine ⟨le_max' _ _ (mem_insert_self _ _),?_⟩
    rcases E.rise_cases A with he|⟨i,h,he⟩
    · rw [he]
      exact ⟨(min_le_left _ _).trans
        (mul_le_of_le_one_left (Data.v_nonneg E.floor hA) (by norm_num)),min_le_right _ _⟩
    rw [← he]
    have hv := (E.bounds (Data.hard_case h.ask.1).small).1
    exact ⟨(mul_le_of_le_one_left hv.le (by norm_num)).trans (h.bound hA).1,
      (mul_le_of_le_one_left hv.le (by norm_num)).trans (h.bound hA).2⟩
  floor j hj := by
    refine ⟨le_max' _ _ (mem_insert_self _ _),?_⟩
    rcases E.fall_cases j with he|⟨k,h,he⟩
    · rw [he]
      exact mul_le_of_le_one_left (Data.ranges (Data.propsF (E.floor hj)).1).2.2.1 (by norm_num)
    rw [← he]
    exact (mul_le_of_le_one_left (E.bounds (Data.hard_case h.ask.1).small).1.le
      (by norm_num)).trans (h.bound hj)
  pair A ha j hj hp := by
    have hl := Data.v_at hj hp
    have hr := Data.u_le ha hp.1
    have h₀ := Data.v_nonneg E.floor ha
    rcases E.rise_cases A with he|⟨i,h,he⟩ <;> rcases E.fall_cases j with hf|⟨k,g,hf⟩
    · rw [he,hf]
      unfold lid
      exact (add_le_add_left (min_le_left _ _) _).trans (by linarith only [hl,hr,h₀])
    · rw [he,← hf]
      unfold lid
      exact (add_le_add_left (min_le_left _ _) _).trans (by linarith only [hl,hr,g.bound hj])
    · linarith only [he,hf,(h.bound ha).1,hl,hr]
    · rw [← he,← hf]
      exact compatible h g ha hj hp

end Event
end
end SAP.Quantitative.Owner
