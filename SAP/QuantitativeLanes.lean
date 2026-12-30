/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativePlacement

@[expose] public section

/-!
# Lanes for tasks of comparable heights

For a fixed dyadic band, the profile load estimate gives at most 16N
simultaneously active tasks taller than half a lane of width band/N.
Color by increasing starts and take the best of 16 groups of N lanes.
-/
namespace SAP.Quantitative.Rows.Bands
open Finset

variable {ι : Type} [LinearOrder ι]
  {X : Instance ι} {s : Finset ι} {rows : Answer ι} {N : ℕ} {n : ℤ}

theorem lane_color (hN : 0 < N)
    (h : ∀ t, (s.filter fun i => X.Active i t).card ≤ 16*N) :
    ∃ f : ι → Fin 16 × Fin N, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X.Meet i j → f i ≠ f j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨i,hi,hl⟩ := exists_max_image s X.start hn
      obtain ⟨f,hf⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun t => (card_le_card (filter_subset_filter _ (erase_subset i s))).trans (h t))
      let u := s.filter (fun j => X.Active j (X.start i))
      have hc : ((u.erase i).image f).card < (univ : Finset (Fin 16 × Fin N)).card := by
        rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
        apply lt_of_le_of_lt card_image_le
        exact (card_lt_card (erase_ssubset (mem_filter.mpr ⟨hi,X.active_start i⟩))).trans_le (h _)
      obtain ⟨c,_,hu⟩ := exists_mem_notMem_of_card_lt_card hc
      have diff (j : ι) (hj : j ∈ s) (ne : j ≠ i) (hm : X.Meet i j) : f j ≠ c :=
        fun e => hu (mem_image.mpr
          ⟨j,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hj,hl j hj,hm.1⟩⟩,e⟩)
      refine ⟨fun j => if j = i then c else f j,?_⟩
      intro j hj k hk ne hm
      dsimp only
      by_cases hji : j = i
      · subst j
        rw [ite_eq_left rfl,ite_eq_right ne.symm]
        exact (diff k hk ne.symm hm).symm
      by_cases hki : k = i
      · subst k
        rw [ite_eq_right hji,ite_eq_left rfl]
        exact diff j hj hji (X.meet_symm hm)
      rw [ite_eq_right hji,ite_eq_right hki]
      exact hf j (mem_erase.mpr ⟨hji,hj⟩) k (mem_erase.mpr ⟨hki,hk⟩) ne hm
    · exact ⟨fun _ => (0,⟨0,hN⟩),fun _ h => False.elim (hn ⟨_,h⟩)⟩

theorem lanes (hN : 0 < N)
    (h : ∀ t, (s.filter fun i => X.Active i t).card ≤ 16*N) :
    ∃ u ⊆ s, X.value s ≤ 16*X.value u ∧
      ∃ f : ι → Fin N, ∀ i ∈ u, ∀ j ∈ u, i ≠ j → X.Meet i j → f i ≠ f j := by
  obtain ⟨f,hf⟩ := lane_color hN h
  let value (c : Fin 16) := X.value (s.filter (fun i => (f i).1 = c))
  obtain ⟨c,_,hc⟩ := exists_max_image univ value univ_nonempty
  have he : ∑ k, value k = X.value s := sum_fiberwise s (fun i => (f i).1) X.profit
  have hh := sum_le_sum hc
  rw [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  refine ⟨_,filter_subset _ _,hh,fun i => (f i).2,?_⟩
  intro i hi j hj ne hm e
  obtain ⟨hi,he₁⟩ := mem_filter.mp hi
  obtain ⟨hj,he₂⟩ := mem_filter.mp hj
  exact hf i hi j hj ne hm (Prod.ext (he₁.trans he₂.symm) e)

def InClass (X : Instance ι) (n : ℤ) (N : ℕ) (i : ι) :=
  size n < 2*(N:ℚ)*X.height i ∧ (N:ℚ)*X.height i ≤ size n

instance (X : Instance ι) (n : ℤ) (N : ℕ) (i : ι) : Decidable (InClass X n N i) := by
  unfold InClass; infer_instance

omit [LinearOrder ι] in
theorem active_bound (h : Load X rows s) (hg : ∀ i ∈ s, bucket X rows i = n)
    (hc : ∀ i ∈ s, InClass X n N i) (t : ℚ) :
    (s.filter fun i => X.Active i t).card ≤ 16*N := by
  let u := s.filter fun i => X.Active i t
  have hl : ∑ i ∈ u, X.height i ≤ 8*size n := by
    have hu : u ⊆ s.filter (fun i => bucket X rows i = n ∧ X.Active i t) := by
      intro i hi
      obtain ⟨hi',ha⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi',hg i hi',ha⟩
    exact (sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => (X.pos i).le)).trans (h.class_load n t)
  have he : ∑ _i ∈ u, size n ≤ ∑ i ∈ u, 2*(N:ℚ)*X.height i :=
    sum_le_sum fun i hi => (hc i (mem_filter.mp hi).1).1.le
  rw [sum_const,nsmul_eq_mul,← mul_sum] at he
  have hu : (u.card:ℚ) ≤ 16*N := by
    apply le_of_mul_le_mul_right _ (size_pos n)
    linarith only [he,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)]
  exact_mod_cast hu

variable (X n N)

def position (c : Fin N) := lo X n + (c.val:ℚ)*(size n / N)

omit [LinearOrder ι] in
theorem lane_height (c : Fin N) {i : ι} (hi : InClass X n N i) :
    X.height i ≤ size n / N := by
  have hn : (0:ℚ) < N := by exact_mod_cast (show 0 < N from Nat.zero_lt_of_lt c.isLt)
  rw [le_div_iff₀ hn,mul_comm]
  exact hi.2

omit [LinearOrder ι] in
theorem position_range (c : Fin N) {i : ι} (hi : InClass X n N i) :
    lo X n ≤ position X N n c ∧ position X N n c + X.height i ≤ lo X n + size n := by
  have hn : (0:ℚ) < N := by exact_mod_cast (show 0 < N from Nat.zero_lt_of_lt c.isLt)
  have hs := div_pos (size_pos n) hn
  have he := mul_le_mul_of_nonneg_right
    (show (c.val:ℚ)+1 ≤ N by exact_mod_cast c.isLt) hs.le
  rw [mul_div_cancel₀ _ hn.ne'] at he
  unfold position
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs.le),
    by linarith only [he,lane_height X N n c hi]⟩

omit [LinearOrder ι] in
theorem position_sep {c d : Fin N} (hlt : c < d) {i : ι} (hi : InClass X n N i) :
    position X N n c + X.height i ≤ position X N n d := by
  have hs := div_nonneg (size_pos n).le (Nat.cast_nonneg N)
  have he := mul_le_mul_of_nonneg_right
    (show (c.val:ℚ)+1 ≤ d.val by exact_mod_cast (show c.val+1 ≤ d.val from hlt)) hs
  unfold position
  linarith only [he,lane_height X N n c hi]

end SAP.Quantitative.Rows.Bands
