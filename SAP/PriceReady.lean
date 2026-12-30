/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceStep
public import SAP.PriceSpace

@[expose] public section

/-! The comparison family induces a consistent invoice at every price
window. Each small task belongs to the first window at which it meets a
selected mark. -/
namespace SAP.Quantitative.Price.Layer
open Cells Finset
open Position (Sides Choice sub_near)
open Tiny.Layer (Table room contained credit clean boundary within_cut cash)

variable {ι : Type} [DecidableEq ι] (P : Classes ι) (V : Plan) (y : ι → ℝ)
    (D : ι → Bool) (a : Bool) (U : Finset ι) (r t : ℕ) (w : ι → ℚ)

noncomputable def invoice : Invoice ι :=
  ⟨marks P V y a U r, keeps P V y D a U r t, picked P V y a r, level P V y a U r, w⟩

variable {P V y D a U r t w} {m : ℕ} (T : Schedule P.X m) {z : ι → Choice}
  {k : ℤ} {ks : List ℤ}

theorem avoids (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (hu : U ⊆ (graph P y D V.δ).left a)
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ marks P V y a U r, ¬P.X.Meet i j)
    (hks : ∀ j ∈ ks, k < j)
    (j : ι) (hj : j ∈ (invoice P V y D a U r t w).current k)
    (i : ι) (hi : (invoice P V y D a U r t w).target ks P.X i ≠ 0) : ¬P.X.Meet i j := by
  change j ∈ (marks P V y a U r).filter (fun j => picked P V y a r j = k) at hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  have ht := (marked hy hu hj).1
  intro hm
  have hw' : w i = 0 := by_contra fun hn => hw _ hn _ hj hm
  have hm' : i ∉ (invoice P V y D a U r t w).fromTall ks := by
    intro h
    obtain ⟨hi',hg⟩ := mem_filter.mp h
    have hh := hks _ hg
    exact Classes.tall_separated hy hr (marked hy hu hi').1 ht
      (by rintro rfl; exact (ne_of_lt hh) he.symm) hm
  have ht' : i ∉ (invoice P V y D a U r t w).fromSmall ks := by
    intro h
    have hh := hks _ (mem_filter.mp h).2
    have hu' := earlier (i := i) (j := j) (P := P) (V := V) (y := y) (a := a)
      (U := U) (r := r) (mem_inter.mpr ⟨mem_filter.mpr ⟨ht,hm⟩,hj⟩)
    exact (not_lt_of_ge (hu'.trans_eq he)) hh
  unfold Invoice.target at hi
  simp only [cash, ite_eq_right hm', ite_eq_right ht', mul_zero, add_zero] at hi
  exact hi hw'

theorem ready [Fintype ι] (hy : P.X.Fits P.s y) (hd : Sides P y D)
    (hs : P.τ = Cutoff.σ) (hr : 2*P.r < P.X.capacity)
    (hu : U ⊆ (graph P y D V.δ).left a) (ht : t ∈ range trials)
    (hz : ∀ j ∈ marks P V y a U r, Shift P V y a j (picked P V y a r j) (z j))
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ marks P V y a U r, ¬P.X.Meet i j)
    (hks : ∀ j ∈ ks, k < j) :
    Ready T (invoice P V y D a U r t w) k ks (clean P T) P.r (V.scale k) t y D a z := by
  let I := invoice P V y D a U r t w
  have tall (j : ι) (h : j ∈ I.current k) : j ∈ P.H :=
    (marked hy hu (mem_filter.mp h).1).1
  have spec (i : ι) (h : i ∈ I.tasks k) :
      i ∈ keeps P V y D a U r t ∧ level P V y a U r i = k := mem_filter.mp h
  have active (i : ι) (h : i ∈ I.tasks k) := near_sub (kept (spec i h).1).1
  refine ⟨fun h => (lt_irrefl k) (hks k h),?_,?_,?_,avoids hy hr hu hw hks,?_,
    hy.restrict (fun i hi => sub_near P (active i hi)),?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    have hc := (marked hy hu hj)
    refine ⟨(Classes.mem_tall hc.1).2,?_⟩
    rw [← he]
    exact (hz j hj).space hy hc.1 hc.2
  · exact fun i hi j hj => Classes.tall_separated hy hr (tall i hi) (tall j hj)
  · exact fun j hj => boundary hy hr T (tall j hj)
  · intro i hi
    have h := (mem_filter.mp (mem_filter.mp (active i hi)).1).1
    exact lt_of_not_ge (mem_filter.mp h).2
  · intro i hi
    obtain ⟨j,hj,he⟩ := least (kept (spec i hi).1).1
    exact ⟨j,mem_filter.mpr ⟨(mem_inter.mp hj).2,he.trans (spec i hi).2⟩,
      (mem_filter.mp (mem_inter.mp hj).1).2⟩
  · exact fun _ _ j hj hm _ _ hl hu hi => within_cut hl hu hi (tall j hj) hm
  · exact fun i hi => placement hy hd hs hu ht (spec i hi).1 (spec i hi).2
  · intro i hi c hc j hj hm
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    have h : picked P V y a r j = k := he
    have h' := hz j hj
    rw [h] at h'
    exact available hy hd hu (spec i hi).1 hj h h' hc hm

end SAP.Quantitative.Price.Layer
