/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBandMenu

@[expose] public section

/-!
# The one-sided comparison before thinning

Independent band trials give a concrete assignment for all bodies of
relative height at most one quarter. Combining this guarantee with
any solver that recovers half the charged profile class gives the
required weak coefficient with the whole explicit reward.
-/
namespace SAP.Quantitative.Rows.Bands
open Finset Cells
attribute [local irreducible] bandBest

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    {X : Instance ι} {m : ℕ} (T : Schedule X m) (rows a : Answer ι)

def unionBest : Answer ι :=
  ⟨(levels X rows).biUnion (fun n => (bandBest T rows a n).tasks),
    fun i => (bandBest T rows a (bucket X rows i)).addr i⟩

def weak := combine a (unionBest T rows a).tasks (unionBest T rows a).addr

theorem union_mem {i : ι} (hi : i ∈ (unionBest T rows a).tasks) :
    bucket X rows i ∈ levels X rows ∧ i ∈ (bandBest T rows a (bucket X rows i)).tasks := by
  obtain ⟨n,hn,hi⟩ := mem_biUnion.mp hi
  rw [((bandBest_sound T rows a hn).2 i hi).1.1]
  exact ⟨hn,hi⟩

theorem union_spec {i : ι} (hi : i ∈ (unionBest T rows a).tasks) :
    Eligible X rows a (bucket X rows i) i ∧
    lo X (bucket X rows i) ≤ (unionBest T rows a).addr i ∧
    (unionBest T rows a).addr i + X.height i ≤ lo X (bucket X rows i) + size (bucket X rows i) := by
  obtain ⟨hn,hc⟩ := union_mem T rows a hi
  exact (bandBest_sound T rows a hn).2 i hc

theorem union_valid : X.Valid (unionBest T rows a) := by
  have across (i j : ι) (hi : i ∈ (unionBest T rows a).tasks) (hj : j ∈ (unionBest T rows a).tasks)
      (he : bucket X rows j < bucket X rows i) :
      ((unionBest T rows a).addr i:ℝ) + X.height i ≤ (unionBest T rows a).addr j := by
    have hu := (union_spec T rows a hi).2.2
    have hl := (union_spec T rows a hj).2.1
    exact_mod_cast (hu.trans (sep X he)).trans hl
  constructor
  · intro i hi
    obtain ⟨hn,hc⟩ := union_mem T rows a hi
    exact (bandBest_sound T rows a hn).1.bottom i hc
  · intro i hi
    obtain ⟨hn,hc⟩ := union_mem T rows a hi
    exact (bandBest_sound T rows a hn).1.top i hc
  · intro i hi j hj ne hm
    rcases lt_trichotomy (bucket X rows i) (bucket X rows j) with he | he | he
    · exact Or.inr (across j i hj hi he)
    · obtain ⟨hn,hc⟩ := union_mem T rows a hi
      have hd := (union_mem T rows a hj).2
      simp only [unionBest]
      rw [← he] at hd ⊢
      exact (bandBest_sound T rows a hn).1.sep i hc j hd ne hm
    · exact Or.inl (across i j hi hj he)

theorem weak_spec (ha : X.Valid a) :
    X.Valid (weak T rows a) ∧ X.value (weak T rows a).tasks =
      X.value a.tasks + ∑ n ∈ levels X rows, X.value (bandBest T rows a n).tasks := by
  have hf : ∀ i ∈ (unionBest T rows a).tasks, ∃ n, Free X (lo X) size a i n ∧
      lo X n ≤ (unionBest T rows a).addr i ∧
      (unionBest T rows a).addr i + X.height i ≤ lo X n + size n := by
    intro i hi
    obtain ⟨⟨_,hne,hj⟩,hb⟩ := union_spec T rows a hi
    exact ⟨_,⟨hne,fun j h hm => Or.inr (hj j h hm)⟩,hb⟩
  obtain ⟨hv,he⟩ := combine_valid ha (union_valid T rows a) hf
  refine ⟨hv,he.trans (congrArg (X.value a.tasks + ·) ?_)⟩
  apply sum_biUnion
  intro n hn k hk hne
  apply disjoint_left.mpr
  intro i hi hj
  exact hne ((((bandBest_sound T rows a hn).2 i hi).1.1).symm.trans
    ((bandBest_sound T rows a hk).2 i hj).1.1)

variable {rows a} {s : Finset ι}

theorem weak_bound (ha : X.Valid a) (h : Load X rows s) (ho : Offered X rows a s)
    (ht : ∀ i ∈ s, 4*X.height i ≤ width X rows i) :
    X.value a.tasks + X.value s/3216 ≤ X.value (weak T rows a).tasks := by
  rw [(weak_spec T rows a ha).2]
  apply add_le_add_right
  have he : X.value s =
      ∑ n ∈ levels X rows, X.value (s.filter fun i => bucket X rows i = n) := by
    symm
    exact sum_fiberwise_of_maps_to
      (fun i hi => mem_image_of_mem (bucket X rows)
        (mem_filter.mpr ⟨mem_univ i,h.pos hi⟩)) X.profit
  rw [he,div_le_iff₀ (by norm_num),mul_comm,mul_sum]
  apply sum_le_sum
  intro n hn
  exact bandBest_bound T hn (h.restrict (filter_subset _ _)) (fun _ hi => (mem_filter.mp hi).2)
    (fun i hi => ht i (mem_filter.mp hi).1) (ho.restrict (filter_subset _ _))

/-- The extra candidate may depend on the input rows and the explicit
placement. Its comparison covers half of any compatible profile class. -/
theorem one_sided (ha : X.Valid a) (h : Load X rows s) (ho : Offered X rows a s)
    (b : Answer ι)
    (solve : ∀ u ⊆ s, X.Valid (combine a u (Profile.base X rows)) →
      (∀ i ∈ u, ∀ j ∈ s, X.Active j (witness X rows i) → X.height j < 4*X.height i) →
      X.value a.tasks + X.value u/2 ≤ X.value b.tasks) :
    X.value a.tasks + X.value s/4096 ≤ max (X.value (weak T rows a).tasks) (X.value b.tasks) := by
  let f (i : ι) := width X rows i < 4*X.height i
  have hs : s.filter f ⊆ s := filter_subset _ _
  have hs' : (s.filter fun i => ¬ f i) ⊆ s := filter_subset _ _
  have h' := weak_bound T ha (h.restrict hs') (ho.restrict hs')
    (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
  obtain ⟨u,hu,hv,hp,_,_⟩ := Profile.comparison (h.restrict hs) ha (ho.restrict hs)
    (fun _ hi => (mem_filter.mp hi).2)
  have he := solve u (hu.trans hs) hv (by
    intro i hi j hj ht
    have h₁ : X.height j ≤ ∑ z ∈ s.filter (fun z => X.Active z (witness X rows i)), X.height z :=
      single_le_sum (f := X.height) (fun j _ => (X.pos j).le) (mem_filter.mpr ⟨hj,ht⟩)
    exact (h₁.trans (h _)).trans_lt ((witness_eq X rows i).trans_lt (mem_filter.mp (hu hi)).2))
  have eq : X.value (s.filter f) + X.value (s.filter fun i => ¬ f i) = X.value s :=
    sum_filter_add_sum_filter_not _ _ _
  apply le_of_not_gt
  intro bad
  obtain ⟨l,r⟩ := max_lt_iff.mp bad
  linarith only [l,r,he,hp,h',eq,X.value_nonneg s]

end SAP.Quantitative.Rows.Bands
