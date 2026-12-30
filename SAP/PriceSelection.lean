/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceMargin

@[expose] public section

/-! Assign each small task to the least selected window it meets.
Neither the comparison set nor these assignments are input data. -/
namespace SAP.Quantitative.Price
open Finset
open Tiny (clearance inward)
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] (P : Classes ι) (V : Plan) (y : ι → ℝ)
    (D : ι → Bool) (a : Bool) (U : Finset ι) (r : ℕ)

structure Chosen (j : ι) (k : ℤ) : Prop where
  phase : V.phase k = r
  low : (V.scale k:ℝ) ≤ clearance P.X y a j
  high : clearance P.X y a j < V.q * (V.scale k:ℝ)
  residual : V.scale k ≤ P.residual j
  cap : P.residual j ≤ K*V.scale k

def picked (j : ι) : ℤ :=
  if h : ∃ k, Chosen P V y a r j k then h.choose else 0
def meets := live P (marks P V y a U r)
def level (i : ι) :=
  if h : (meets P V y a U r i).Nonempty then
    (meets P V y a U r i).inf' h (picked P V y a r) else 0
def near := P.small.filter fun i => (meets P V y a U r i).Nonempty
def gaps := P.rest.filter fun i => ¬(meets P V y a U r i).Nonempty

variable {P V y D a U r} {i j : ι} {k : ℤ}

omit [DecidableEq ι] in
theorem clearance_nonneg (hy : P.X.Fits P.s y) (hj : j ∈ P.H) (a : Bool) :
    0 ≤ clearance P.X y a j :=
  (Tiny.inward_fits hy a).bottom j (Classes.mem_tall hj).1

omit [DecidableEq ι] in
theorem clearance_le (hy : P.X.Fits P.s y) (hj : j ∈ P.H) (a : Bool) :
    clearance P.X y a j ≤ P.residual j := by
  rw [← widths P y a j]
  exact le_add_of_nonneg_right (clearance_nonneg hy hj _)

theorem marked (hy : P.X.Fits P.s y) (hu : U ⊆ (graph P y D V.δ).left a)
    (hj : j ∈ marks P V y a U r) : j ∈ P.H ∧ Chosen P V y a r j (picked P V y a r j) := by
  obtain ⟨hu',hr⟩ := mem_filter.mp hj
  obtain ⟨ht,hp,hf⟩ := mem_left (hu hu')
  have hf' : 0 < fraction := by unfold fraction; positivity
  have hw := (mul_pos hf' hp).trans_le hf
  obtain ⟨l,he,hl,hh⟩ := Plan.mem_hits hw hr
  have h : ∃ k, Chosen P V y a r j k := by
    refine ⟨l,he,hl,hh,Rat.cast_le.mp (hl.trans (clearance_le hy ht _)),?_⟩
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_mul]
    apply le_of_mul_le_mul_left _ hf'
    rw [← mul_assoc,share_mul]
    exact (hf.trans hh.le).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast V.two.le) (Rat.cast_pos.mpr (V.positive l)).le)
  exact ⟨ht,by rw [picked,dite_eq_left h]; exact h.choose_spec⟩

theorem near_sub : near P V y a U r ⊆ P.near := by
  intro i hi
  obtain ⟨hs,j,hj⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hs,j,(mem_inter.mp hj).1⟩

theorem least (hi : i ∈ near P V y a U r) :
    ∃ j ∈ meets P V y a U r i, picked P V y a r j = level P V y a U r i := by
  have h := (mem_filter.mp hi).2
  rw [level,dite_eq_left h]
  exact (exists_mem_eq_inf' h _).imp fun _ h => ⟨h.1,h.2.symm⟩

theorem earlier (hj : j ∈ meets P V y a U r i) :
    level P V y a U r i ≤ picked P V y a r j := by
  rw [level,dite_eq_left (show (meets P V y a U r i).Nonempty from ⟨j,hj⟩)]
  exact inf'_le _ hj

theorem assigned (hy : P.X.Fits P.s y) (hu : U ⊆ (graph P y D V.δ).left a)
    (hi : i ∈ near P V y a U r) (he : level P V y a U r i = k) :
    ∃ j ∈ U, j ∈ P.marks i ∧ Chosen P V y a r j k ∧ P.room i ≤ K*V.scale k := by
  obtain ⟨j,hj,h⟩ := least hi
  obtain ⟨hm,ht⟩ := mem_inter.mp hj
  have hc := (marked hy hu ht).2
  rw [h,he] at hc
  exact ⟨j,(mem_filter.mp ht).1,hm,hc,(P.minimum hm).trans hc.cap⟩

end
end SAP.Quantitative.Price
