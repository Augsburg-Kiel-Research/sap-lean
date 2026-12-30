/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeGrid
public import SAP.Volume
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
# Discrete candidate addresses for common-cut windows

The lists use only the public window endpoints and task heights. Sorting
by the unknown comparison addresses occurs exclusively in the proof.
-/
namespace SAP.Quantitative.Windows

open Finset Thinning

variable {ι : Type} (X : Instance ι) (release deadline : ι → ℚ) (all : Finset ι)

def ends :=
  ((all.image release) ×ˢ grid (insert 0 (all.image X.height)) all.card).image
    (fun z => z.1 + z.2)

theorem ends_card :
    (ends X release all).card ≤
      all.card * ((all.card+1)^3 * ((all.card+1) * (6*all.card*all.card+all.card+1))) := by
  apply card_image_le.trans
  rw [card_product]
  apply Nat.mul_le_mul card_image_le
  have hc : (insert 0 (all.image X.height)).card ≤ all.card+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  apply (grid_card _ _).trans
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (Nat.mul_le_mul_right _ hc)

structure InWindows (s : Finset ι) (y : ι → ℝ) : Prop where
  fits : X.Fits s y
  range : ∀ i ∈ s, (release i : ℝ) ≤ y i ∧ y i + X.height i ≤ deadline i

def Listed (t : Finset ι) (e : ι → ℚ) : Prop :=
  (∀ i ∈ t, e i ∈ ends X release all ∧ release i + X.height i ≤ e i ∧ e i ≤ deadline i) ∧
  (∀ i ∈ t, ∀ j ∈ t, i ≠ j → e i + X.height j ≤ e j ∨ e j + X.height i ≤ e i)

variable {X release deadline all} {s t : Finset ι} {y : ι → ℝ} {time : ℚ}

section Ordered
variable [LinearOrder ι]

theorem within_block (hy : InWindows X release deadline s y)
    (live : ∀ i ∈ s, X.Active i time) (ord : ∀ i ∈ s, ∀ j ∈ s, i < j → y i ≤ y j)
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :
    release a + ∑ i ∈ block s a b, X.height i ≤ deadline b := by
  have sep {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) : y i + X.height i ≤ y j := by
    have hm := X.meet_of_active (live i hi) (live j hj)
    rcases hy.fits.sep i hi j hj hij.ne hm with h | h
    · exact h
    · linarith only [h,ord i hi j hj hij,X.height_pos j]
  have low (i : ι) (hi : i ∈ block s a b) : (release a : ℝ) ≤ y i := by
    obtain ⟨hi,hlo,_⟩ := mem_filter.mp hi
    apply (hy.range a ha).1.trans
    rcases hlo.eq_or_lt with rfl | hh
    · exact le_rfl
    · exact ord a ha i hi hh
  have high (i : ι) (hi : i ∈ block s a b) : y i + X.height i ≤ deadline b := by
    obtain ⟨hi,_,hhi⟩ := mem_filter.mp hi
    apply le_trans _ (hy.range b hb).2
    rcases hhi.eq_or_lt with rfl | hh
    · exact le_rfl
    · exact (sep hi hb hh).trans (le_add_of_nonneg_right (X.height_pos b).le)
  have hw : 0 ≤ deadline b - release a := by
    apply sub_nonneg.mpr
    apply (Rat.cast_le (K := ℝ)).mp
    have h := low b (mem_filter.mpr ⟨hb,hab,le_rfl⟩)
    exact h.trans ((le_add_of_nonneg_right (X.height_pos b).le).trans (hy.range b hb).2)
  have hh := slot_volume (bottom := (release a:ℝ)) hy.fits (block_subset s a b)
    (fun i hi => live i (block_subset s a b hi)) hw low
    (fun i hi => by rw [Rat.cast_sub]; linarith only [high i hi])
  linarith only [hh]

theorem list_ordered (hy : InWindows X release deadline s y)
    (live : ∀ i ∈ s, X.Active i time) (ord : ∀ i ∈ s, ∀ j ∈ s, i < j → y i ≤ y j)
    (h : s ⊆ all) (ht : t ⊆ s) (hs : Slack X.height s t) :
    ∃ e, Listed X release deadline all t e := by
  by_cases hn : 0 < all.card
  · have hw (i : ι) (_ : i ∈ all) := (X.pos i).le
    let A (a b : ι) : Rounded X.height all (block t a b) :=
      Classical.choice (rounded_exists X.height all
        ((block_subset t a b).trans (ht.trans h)) hn hw)
    let candidate (a b : ι) := release a + (A a b).value
    have hopt (b : ι) : ∃ e, b ∈ t →
        (∃ a ∈ t, a ≤ b ∧ e = candidate a b) ∧
        ∀ a ∈ t, a ≤ b → candidate a b ≤ e := by
      by_cases hb : b ∈ t
      · let u := t.filter (· ≤ b)
        have hu : u.Nonempty := ⟨b,mem_filter.mpr ⟨hb,le_rfl⟩⟩
        obtain ⟨a,ha,hm⟩ := exists_max_image u (fun i => candidate i b) hu
        exact ⟨candidate a b,fun _ => ⟨⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2,rfl⟩,
          fun i hi hh => hm i (mem_filter.mpr ⟨hi,hh⟩)⟩⟩
      · exact ⟨0,fun h => (hb h).elim⟩
    choose e he using hopt
    have ordered {i j : ι} (hi : i ∈ t) (hj : j ∈ t) (hij : i < j) :
        e i + X.height j ≤ e j := by
      obtain ⟨a,ha,hai,hc⟩ := (he i hi).1
      have sub : block t a i ⊆ block t a j := by
        intro k hk
        obtain ⟨hk,hl,hr⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨hk,hl,hr.trans hij.le⟩
      have hj' : j ∈ block t a j := mem_filter.mpr ⟨hj,hai.trans hij.le,le_rfl⟩
      have hn' : j ∉ block t a i := fun h' => hij.not_ge (mem_filter.mp h').2.2
      have hext := (A a i).extend_le (A a j) sub hj' hn' (fun k _ => (X.pos k).le)
      rw [hc]
      apply le_trans _ ((he j hj).2 a ha (hai.trans hij.le))
      unfold candidate
      linarith only [hext]
    refine ⟨e,?_,?_⟩
    · intro b hb
      obtain ⟨a,ha,hab,hc⟩ := (he b hb).1
      refine ⟨?_,?_,?_⟩
      · rw [hc]
        exact mem_image.mpr ⟨(release a,(A a b).value),
          mem_product.mpr ⟨mem_image_of_mem release (h (ht ha)),(A a b).listed⟩,rfl⟩
      · apply le_trans _ ((he b hb).2 b hb le_rfl)
        have hmem : b ∈ block t b b := mem_filter.mpr ⟨hb,le_rfl,le_rfl⟩
        have hle := single_le_sum (f := X.height) (fun i _ => (X.pos i).le) hmem
        exact add_le_add_right (hle.trans (A b b).lower_sum) _
      · rw [hc]
        have hle := block_bound X.height s h ht hn hs a b (A a b)
        exact (add_le_add_right hle _).trans
          (within_block hy live ord (ht ha) (ht hb) hab)
    · intro i hi j hj ne
      exact (lt_or_gt_of_ne ne).imp (ordered hi hj) (ordered hj hi)
  · have he := card_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
    have ht' : t = ∅ := by simpa [he] using ht.trans h
    exact ⟨fun _ => 0,by simp [Listed,ht']⟩

end Ordered

/-- Rational lists preserve at least half the profit of every real-address
comparison meeting at one slot. The original task order need not be known. -/
theorem list_half [LinearOrder ι] (hy : InWindows X release deadline s y)
    (live : ∀ i ∈ s, X.Active i time) (h : s ⊆ all) :
    ∃ t ⊆ s, X.value s ≤ 2*X.value t ∧ ∃ e, Listed X release deadline all t e := by
  let key : ι → ℝ ×ₗ ι := fun i => toLex (y i,i)
  have inj : Function.Injective key := fun _ _ he => congrArg Prod.snd (toLex.injective he)
  have mono : ∀ i j, key i ≤ key j → y i ≤ y j :=
    fun _ _ hle => (Prod.Lex.toLex_le_toLex'.mp hle).1
  let _ : LinearOrder ι := LinearOrder.lift' key inj
  have ord (i : ι) (_ : i ∈ s) (j : ι) (_ : j ∈ s) (hij : i < j) : y i ≤ y j :=
    mono i j hij.le
  obtain ⟨t,ht,hp,hs⟩ := thin X.height s X.profit (fun i _ => (X.pos i).le)
  exact ⟨t,ht,hp,list_ordered hy live ord h ht hs⟩

end SAP.Quantitative.Windows
