/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTrimZones

@[expose] public section

/-!
# Trimming one oriented zone

It suffices to compare heights with the far endpoint alone. That
endpoint is at most the lifetime minimum, so removal of bodies that
are large relative to it also removes the large-slack exceptions.
-/
namespace SAP.Quantitative.Trim
open Finset Rows
variable {ι : Type} (X : Instance ι) (a : Answer ι) (s : Finset ι)

def High (R : ι → ℚ) (i : ι) := R i ≤ 2^300 * X.height i

instance (R : ι → ℚ) (i : ι) : Decidable (High X R i) := by unfold High; infer_instance

structure Sector (u : Finset ι) (G : ℚ) : Prop where
  subset : u ⊆ s
  tiny : ∀ i ∈ u, X.height i ≤ width X a i / 2^300
  load : ∀ t z, 0 < z → ∑ i ∈ u.filter (counts X a t z), X.height i ≤ z/1856
  loss : X.value s - X.value u ≤ 21324 * G

structure Returns (R : ι → ℚ) (G : ℚ) : Prop where
  high : X.value (s.filter (High X R)) ≤ 604 * G
  low : proceeds X (s.filter (fun i => ¬ High X R i)) R ≤ 1480 * G

variable {X a s} {u : Finset ι} {p q G t : ℚ} {d : Zone} {y : ι → ℝ} [DecidableEq ι]

theorem sector (hy : Windows.InWindows X (lower X a) (upper X a) s y)
    (ht : ∀ i ∈ s, X.Active i t) (h : ∀ i ∈ s, Zone.In X a y p q d i)
    (hg : Returns X s (fun i => Zone.reach X a p q i d) G) :
    ∃ u, Sector X a s u G := by
  let R (i : ι) := Zone.reach X a p q i d
  let v := s.filter (fun i => ¬High X R i)
  have vs : v ⊆ s := filter_subset _ _
  have hv : Windows.InWindows X (lower X a) (upper X a) v y :=
    ⟨hy.fits.restrict vs,fun _ hi => hy.range _ (vs hi)⟩
  have hw := Zone.class_height hv (fun i hi => ht _ (vs hi)) (fun i hi => h _ (vs hi))
  have hs := retain_sub X v R
  refine ⟨retain X v R,hs.trans vs,?_,retain_load X v R a
    (fun i hi => Zone.distance (h i (vs hi)) (hy.range i (vs hi))),?_⟩
  · intro i hi
    have hh : 2^300 * X.height i < R i := lt_of_not_ge (mem_filter.mp (hs hi)).2
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hh.le.trans (h i (vs (hs hi))).2
  · have hh : X.value (s.filter (High X R)) + X.value v = X.value s :=
      sum_filter_add_sum_filter_not _ _ _
    have hl := retain_cost X v R hw
    have he : proceeds X v R ≤ 1480*G := hg.low
    have hm : X.value (s.filter (High X R)) ≤ 604*G := hg.high
    linarith only [hh,hl,he,hm]

def zones : Finset Zone := {.left,.middleUp,.middleDown,.right}

theorem mem_zones (d : Zone) : d ∈ zones := by cases d <;> simp [zones]

theorem sum_union_bound (s t : Finset ι) (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) :
    (s ∪ t).sum w ≤ s.sum w + t.sum w := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hw i)

theorem union_bound {α : Type} (v : Finset α) (f : α → Finset ι)
    (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) {b : ℚ} (h : ∀ d ∈ v, (f d).sum w ≤ b) :
    (v.biUnion f).sum w ≤ v.card * b := by
  classical
  induction v using Finset.induction_on with
  | empty => simp
  | @insert i v hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (sum_union_bound _ _ w hw).trans (add_le_add (h _ (mem_insert_self _ _))
      (ih fun d hd => h _ (mem_insert_of_mem hd)))

theorem combine {u v : Zone → Finset ι} (h : ∀ d, Sector X a (v d) (u d) G)
    (hs : ∀ d, v d ⊆ s)
    (hc : X.value s ≤ X.value (zones.biUnion v) + 2*G) (hg : 0 ≤ G) :
    cost X a s ≤ 86000*G := by
  let U := zones.biUnion u
  let b (d : Zone) := v d \ u d
  have hn : zones.card = 4 := by decide
  have hu : U ⊆ s := by
    intro i hi
    obtain ⟨d,_,he⟩ := mem_biUnion.mp hi
    exact hs _ ((h d).subset he)
  have ht : Thin X a U := by
    constructor
    · intro i hi
      obtain ⟨d,_,he⟩ := mem_biUnion.mp hi
      exact (h d).tiny i he
    · intro t z hz
      have he : U.filter (counts X a t z) =
          zones.biUnion (fun d => (u d).filter (counts X a t z)) := by
        exact filter_biUnion _ _ _
      rw [he]
      have hh := union_bound zones (fun d => (u d).filter (counts X a t z)) X.height
        (fun i => (X.pos i).le) (fun d _ => (h d).load t z hz)
      rw [hn] at hh
      norm_num at hh
      linarith only [hh]
  have hb (d : Zone) : X.value (b d) ≤ 21324*G := by
    have he : X.value (b d) + X.value (u d) = X.value (v d) := sum_sdiff (h d).subset
    linarith only [he,(h d).loss]
  have hd : X.value (zones.biUnion b) ≤ zones.card * (21324*G) :=
    union_bound zones b X.profit X.profit_nonneg (fun d _ => hb d)
  rw [hn] at hd
  norm_num at hd
  have hsub : zones.biUnion v ⊆ U ∪ zones.biUnion b := by
    intro i hi
    obtain ⟨d,he,hm⟩ := mem_biUnion.mp hi
    by_cases hx : i ∈ u d
    · exact mem_union_left _ (mem_biUnion.mpr ⟨d,he,hx⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨d,he,mem_sdiff.mpr ⟨hm,hx⟩⟩)
  have hw : X.value (zones.biUnion v) ≤ X.value U + X.value (zones.biUnion b) :=
    (X.value_mono hsub).trans (sum_union_bound _ _ _ X.profit_nonneg)
  unfold cost
  linarith only [hw,hd,hc,hg,(best_spec X a s).2.2 _ hu ht]

end SAP.Quantitative.Trim
