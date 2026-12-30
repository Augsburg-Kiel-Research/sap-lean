/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeDominant

@[expose] public section

/-!
# Bounding the profit lost at the two edges

Each edge uses two ordinary one-sided comparisons. The comparison
instances contain zero-profit copies and are determined entirely by
the chosen flush rows. The reflected comparison reverses the order
of the rows, while their total profit is unchanged.
-/
namespace SAP.Quantitative.Rows

open Finset
variable {ι : Type} {X : Instance ι} {m s : Finset ι} {y : ι → ℝ} {u : ℝ} {r : Answer ι}

def swapRows (X : Instance ι) (r : Answer ι) := orient X r r.tasks (fun _ => false)

theorem Flush.swapRows (h : Flush X r) : Flush X (Rows.swapRows X r) :=
  h.orient (Subset.refl _) (by intros; rfl)

theorem NearEdges.reversed_down (h : NearEdges X m y u) {j : ι} (hj : j ∈ m) :
    ((stack X (swapRows X (push X m y u))).addr j:ℝ) ≤ mirror X y j := by
  rcases stack_source X (swapRows X (push X m y u)) j with hz | ⟨hne,k,hk,hm,hz,he⟩
  · rw [hz,Rat.cast_zero]; exact (mirror_fits h.fits).bottom j hj
  · have ne : j ≠ k := fun he => hne (he.symm ▸ hz)
    rw [he]
    rcases h.fits.sep j hj k hk ne hm with hv | hv
    · unfold mirror
      linarith only [hv,h.fits.top k hk]
    · have h₁ : (push X m y u).addr k = 0 := ite_eq_left (h.opposite hk hj hv).1
      have h₂ : (push X m y u).addr j ≠ 0 :=
        ((h.flush.distinct hj hk ne hm).resolve_left (fun e => e.2 h₁)).1
      exact False.elim (hne (ite_eq_left (decide_eq_false h₂)))

theorem NearEdges.reversed_above [DecidableEq ι] (h : NearEdges X m y u) (hd : Disjoint m s)
    (hy : X.Fits (m ∪ s) y) (hu : ∀ i ∈ s, y i < u) :
    Above X (stack X (swapRows X (push X m y u))) s (mirror X y) := by
  refine ⟨(mirror_fits hy).restrict subset_union_right,hd,?_⟩
  intro i hi j hj hm
  have ne : i ≠ j := fun e => disjoint_left.mp hd hj (e ▸ hi)
  rcases hy.sep i (mem_union_right _ hi) j (mem_union_left _ hj) ne hm with he | he
  · have hr := h.reversed_down hj
    unfold mirror at hr ⊢
    linarith only [hr,he]
  · linarith only [he,hu i hi,h.tall j hj,h.fits.bottom j hj]

end SAP.Quantitative.Rows

noncomputable section
namespace SAP.Quantitative.Rows.Copies
open Finset
variable {ι : Type} [LinearOrder ι] {X : Instance ι} {r : Answer ι}
    {s : Finset ι} {y : ι → ℝ} {w : ℝ}

/-- The score requirement on ordinary one-sided trials with zero-profit
copies. The actual answer is obtained by projecting away those copies. -/
def LowScore (X : Instance ι) (r : Answer ι) (w : ℝ) : Prop :=
  ∀ c v, Load (data X r) (profile r c) v →
    Bands.Offered (data X r) (profile r c) (lift (stack X r)) v →
    w*((data X r).value (lift (stack X r)).tasks:ℝ) +
    oneSide*(w*((data X r).value v:ℝ)) ≤ 2+b

theorem LowScore.bound (low : LowScore X r w) (hr : Flush X r) (hy : Above X (stack X r) s y)
    (hw : 0 ≤ w) (hl : 2-3/4*E ≤ w*(X.value r.tasks:ℝ)) :
    w*(X.value s:ℝ) ≤ 2*E/oneSide := by
  have one (c : Bool) :
      oneSide * (w*(X.value (s.filter (Dominant X r c)):ℝ)) ≤ E := by
    have hu : s.filter (Dominant X r c) ⊆ s := filter_subset _ _
    have hb : Above X (stack X r) (s.filter (Dominant X r c)) y :=
      ⟨hy.1.restrict hu,hy.2.1.mono_right hu,fun i hi => hy.2.2 i (hu hi)⟩
    have h := low c _ (load hr hb c) (offered hr hb.2.1 (fun _ hi => (mem_filter.mp hi).2))
    unfold data lift at h
    rw [orig_value,orig_value] at h
    have he : b ≤ E/4 := by norm_num [b,E]
    rw [show (stack X r).tasks = r.tasks from rfl] at h
    linarith only [h,hl,he]
  have hs := Rat.cast_le (K := ℝ) |>.mpr (side_profit X r s)
  rw [Rat.cast_add] at hs
  have hh := mul_le_mul_of_nonneg_left hs hw
  have hp : 0 < oneSide := by norm_num [oneSide]
  rw [le_div_iff₀ hp]
  linarith only [one true,one false,mul_le_mul_of_nonneg_left hh hp.le]

end SAP.Quantitative.Rows.Copies

namespace SAP.Quantitative.Cutoff
open Finset Rows
variable {ι : Type} [LinearOrder ι] (X : Instance ι) (k : ℕ) (s : Finset ι) (y : ι → ℝ)

def reverseRows := swapRows X (pushed X k s y)

theorem exterior_loss (hy : X.Fits s y) (hp : 0 < X.value s)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32)
    (hm : ((classes X k s).mass hp).M - 6*b ≤
      3/(X.value s:ℝ)*(X.value (pushed X k s y).tasks:ℝ))
    (top : Copies.LowScore X (pushed X k s y) (3/(X.value s:ℝ)))
    (bottom : Copies.LowScore X (reverseRows X k s y) (3/(X.value s:ℝ))) :
    3/(X.value s:ℝ)*((X.value (classes X k s).small:ℝ)-X.value (middleSmall X k s y)) ≤
      4*E/oneSide := by
  let v := (classes X k s).small
  let u := edgeWidth X k
  let l := v.filter (fun i => y i < u)
  let r := v.filter (fun i => (X.capacity:ℝ) - u < y i + X.height i)
  have he : X.value v ≤ X.value (middleSmall X k s y) + X.value l + X.value r := by
    unfold middleSmall l r Instance.value
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases h : Interior X y u i
    · rw [ite_eq_left h]; split_ifs <;> linarith only [X.profit_nonneg i]
    · rw [ite_eq_right h]
      unfold Interior at h
      split_ifs <;> try linarith only [X.profit_nonneg i]
      exact False.elim (h ⟨le_of_not_gt (by assumption),le_of_not_gt (by assumption)⟩)
  have hx : rowSet X k s y ∪ v ⊆ s :=
    union_subset (fun _ hi => (row_mem X k s y hi).1)
      (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1)
  have hd : Disjoint (rowSet X k s y) v :=
    disjoint_left.mpr fun _ hj hi => (mem_filter.mp hi).2 (row_mem X k s y hj).2
  have hv := row_near X k s y hy
  have hb : 2-3/4*E ≤ 3/(X.value s:ℝ)*(X.value (pushed X k s y).tasks:ℝ) := by
    have ha := hn.medium.1
    norm_num [b,E] at ha hm ⊢
    linarith only [ha,hh,hm]
  have hw : 0 ≤ 3/(X.value s:ℝ) := div_nonneg (by norm_num) (Rat.cast_nonneg.mpr hp.le)
  have hl : l ⊆ v := filter_subset _ _
  have hr : r ⊆ v := filter_subset _ _
  have h₁ := top.bound hv.flush (hv.above (hd.mono_right hr)
    (hy.restrict ((union_subset_union_right hr).trans hx))
    (fun _ hi => (mem_filter.mp hi).2)) hw hb
  have h₂ := bottom.bound hv.flush.swapRows (hv.reversed_above (hd.mono_right hl)
    (hy.restrict ((union_subset_union_right hl).trans hx))
    (fun _ hi => (mem_filter.mp hi).2)) hw hb
  have hle := Rat.cast_le (K := ℝ) |>.mpr he
  rw [Rat.cast_add,Rat.cast_add] at hle
  unfold v at hle
  norm_num [oneSide] at h₁ h₂ ⊢
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hle hw]

end SAP.Quantitative.Cutoff
