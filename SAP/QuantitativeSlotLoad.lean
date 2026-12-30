/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlotLabels

@[expose] public section

/-!
# Fractional assignments through time compression

A simultaneous set of compressed tasks is simultaneous in the original
instance, by taking the latest original start among those tasks.
The extra labels carry no demand and no profit.
-/
namespace SAP.Quantitative.Path.Slots
open Finset Cells
variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : Instance ι} {m : ℕ} (T : Schedule X m)

def extend (m : ℕ) (x : ι → κ → ℚ) (i : Label ι m) :=
  Sum.elim x (fun _ _ => 0) (ofLex i)

def back (d : Label ι m → Option κ) (i : ι) := d (orig i)

theorem sum_orig (f : Label ι m → ℚ) (hf : ∀ t, f (point t) = 0) :
    ∑ i, f i = ∑ i, f (orig i) := by
  rw [← sum_map]
  symm
  apply sum_subset (subset_univ _)
  intro x _ hx
  rcases cases x with ⟨i,rfl⟩ | ⟨t,rfl⟩
  · exact (hx (mem_map.mpr ⟨i,mem_univ _,rfl⟩)).elim
  · exact hf t

theorem overlap (t : ℚ) :
    ∃ r, ∀ i, (data T).Active (orig i) t → X.Active i r := by
  let s := univ.filter (fun i => (data T).Active (orig i) t)
  by_cases hn : s.Nonempty
  · obtain ⟨i,hi,he⟩ := exists_max_image _ X.start hn
    refine ⟨X.start i,?_⟩
    intro j hj
    have hm := (meet T j i).mp ((data T).meet_of_active hj (mem_filter.mp hi).2)
    exact ⟨he j (mem_filter.mpr ⟨mem_univ _,hj⟩),hm.2⟩
  · exact ⟨0,fun i hi => (hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim⟩

theorem fractional {x : ι → κ → ℚ} {w : κ → ℚ} {η : ℚ} (h : Fractional X w η x) :
    Fractional (data T) w η (extend m x) := by
  refine ⟨h.positive,?_,?_,?_,?_⟩
  · intro j c
    rcases cases j with ⟨i,rfl⟩ | ⟨t,rfl⟩
    · exact h.nonneg _ _
    · exact le_rfl
  · intro j
    rcases cases j with ⟨i,rfl⟩ | ⟨t,rfl⟩
    · exact h.unit _
    · change ∑ _ : κ, (0:ℚ) ≤ 1
      simp
  · intro j c hi
    rcases cases j with ⟨i,rfl⟩ | ⟨t,rfl⟩
    · exact h.small _ _ hi
    · exact False.elim (lt_irrefl (0:ℚ) hi)
  · intro c t
    rw [sum_orig _ (fun _ => zero_mul _)]
    obtain ⟨r,hr⟩ := overlap T t
    apply le_trans _ (h.load c r)
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (h.nonneg i c)
    unfold demand
    split
    next hi => rw [ite_eq_left (hr _ hi)]; exact le_rfl
    next => split <;> first | exact (X.pos _).le | exact le_rfl

theorem profit (x : ι → κ → ℚ) :
    fractionalValue (data T) (extend m x) = fractionalValue X x := by
  rw [fractionalValue,sum_orig]
  · rfl
  · intro t
    exact sum_eq_zero (fun _ _ => zero_mul _)

omit [Fintype κ] in
theorem assigned_eq {d : Label ι m → Option κ} (h : ∀ t, d (point t) = none) :
    assigned d = (assigned (back d)).map orig := by
  ext i
  rcases cases i with ⟨i,rfl⟩ | ⟨t,rfl⟩
  · rw [mem_map]
    constructor
    · exact fun hi => ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩
    · rintro ⟨j,hj,he⟩
      obtain rfl := orig.injective he
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  · constructor
    · intro hi
      have hh := (mem_filter.mp hi).2
      simp [h t] at hh
    · intro hi
      obtain ⟨i,_,he⟩ := mem_map.mp hi
      have eq : Sum.inl i = (Sum.inr t : ι ⊕ Fin m) := congrArg ofLex he
      contradiction

end SAP.Quantitative.Path.Slots
