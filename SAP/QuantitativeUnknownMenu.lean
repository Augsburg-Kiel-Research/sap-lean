/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeUnknownSurvivors

@[expose] public section

/-!
# Low tall profit with both rows unknown

All four search procedures depend only on the input. The outstanding
geometric requirement on this branch is the density estimate for
short, marked tasks with opposite dangerous neighbors.
-/
namespace SAP.Quantitative.Cutoff
open Finset Rows
attribute [local irreducible] Tile.constant Tile.cut Path.Sweep.weak Shadow.cap firstOutputs

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : Instance ι) (k : ℕ) (s : Finset ι) (y : ι → ℝ)
    {m : ℕ} (T : Cells.Schedule X m)

def unknownMenu :=
  [Path.Sweep.weak T (permit X k),Shadow.cap X (permit X k),
   Tile.constant T (smallInput X k), Tile.cut X (smallInput X k) (2^27)]

theorem unknown_valid : ∀ a ∈ unknownMenu X k T, X.Valid a := by
  intro a ha
  simp only [unknownMenu,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact Path.Sweep.weak_valid _ _
  · exact Shadow.cap_valid _ _
  · exact Tile.constant_valid _ _
  · exact Tile.cut_valid _ _

theorem unknown_constant_loss (hp : 0 < X.value s) (hy : X.Fits s y)
    (lower : 2-E ≤ 3/(X.value s:ℝ)*(X.value (pushed X k s y).tasks:ℝ))
    (low : 3/(X.value s:ℝ)*
      (X.value (Tile.constant T (smallInput X k)).tasks:ℝ) ≤ 2+b)
    (u : Finset ι) (hu : u ⊆ middleSmall X k s y)
    (hc : ∀ i ∈ u, ConstantPair X (pushed X k s y) i) :
    3/(X.value s:ℝ)*(X.value u:ℝ) ≤ 4*E := by
  have hs : u ⊆ (classes X k s).small := hu.trans (filter_subset _ _)
  have he : u ⊆ s := fun _ hi => (mem_filter.mp (mem_filter.mp (hs hi)).1).1
  have hv := Tile.constant_bound T (smallInput X k) (row_flush X k s y hy) (disjoint_input X k s y)
    (hs.trans (small_sub X k s)) (hy.restrict he)
    (fun i hi _ hj => row_separation X k s y hy (he hi) (mem_filter.mp (hu hi)).2 hj) hc
  have hsc : (0:ℝ) ≤ 3/(X.value s:ℝ) := div_nonneg (by norm_num) (Rat.cast_nonneg.mpr hp.le)
  have hh := mul_le_mul_of_nonneg_left ((Rat.cast_le (K := ℝ)).mpr hv) hsc
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at hh
  have hb : 3*b ≤ E := by norm_num [b,E]
  linarith only [hh,low,lower,hb]


def Density :=
  ∀ z, Bounded X (pushed X k s y) (smallInput X k) (middleSmall X k s y) z →
    ∃ u ⊆ z, Bands.Spread X (pushed X k s y) u ∧
      3/(X.value s:ℝ)*((X.value z:ℝ)-X.value u) ≤ densityBudget

theorem unknown_gain (h : Retained X k s) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (hi : ids.Nodup) (all : ∀ i, i ∈ ids)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32)
    (low : ∀ a, Covers X s (firstOutputs X k ids hi all) a → a ≤ 2+b)
    (density : Density X k s y) :
    ∃ a ∈ unknownMenu X k T, 2+b < 3/(X.value s:ℝ)*(X.value a.tasks:ℝ) := by
  by_contra! hlow
  have hw := hlow _ List.mem_cons_self
  have he := hlow _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc := hlow _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hb := hlow _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨hr,hm,hl,hu⟩ := row_bounds X k s y h hy hp ids hi all hn hh low
  have hsc : 0 ≤ 3/(X.value s:ℝ) := div_nonneg (by norm_num) (Rat.cast_nonneg.mpr hp.le)
  have hg : Tests X k s y := by
    refine ⟨cap_loss X k s y hy hp hn hh hm he,?_,
      unknown_constant_loss X k s y T hp hy hl hc,density⟩
    intro a u ha hs ho
    exact menu_low T _ hr (permit_rows X k s y) (fun i hi => permit_small X k s i (hs hi))
      ((small_load X k s y hy).restrict hs) hsc hw _ ha ho
  obtain ⟨u,hv⟩ := hg.remaining X k s y hy hp hl hu
  rw [div_mul_eq_mul_div] at hm
  have hs := survivors X k s y hp hy hn hm hv
  have ht := hs.unknown_gain T (permit X k) (permit_rows X k s y)
    (fun i hi => permit_small X k s i (hv.subset hi))
    ((small_load X k s y hy).restrict hv.subset) hn hh
  exact ht.elim hw.not_gt hb.not_gt

theorem unknown_surplus (h : Retained X k s) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ids : List ι) (hi : ids.Nodup) (all : ∀ i, i ∈ ids)
    (hn : ((classes X k s).mass hp).Near) (hh : ((classes X k s).mass hp).H ≤ 1/2^32)
    (density : Density X k s y) :
    ∃ score, Covers X s (unknownMenu X k T ++ firstOutputs X k ids hi all) score ∧
      2+b < score := by
  by_contra! low
  have h₁ : ∀ a, Covers X s (firstOutputs X k ids hi all) a → a ≤ 2+b := by
    rintro a ⟨b,hb,he⟩
    exact low a ⟨b,List.mem_append.mpr (Or.inr hb),he⟩
  obtain ⟨a,ha,hg⟩ := unknown_gain X k s y T h hy hp ids hi all hn hh h₁ density
  rw [div_mul_eq_mul_div] at hg
  have hv := (lt_div_iff₀ (Rat.cast_pos.mpr hp)).mp hg
  have hf : 0 < 2^16*f := by norm_num [f]
  exact (low (2+b+2^16*f) ⟨_,List.mem_append.mpr (Or.inl ha),by
    rw [add_sub_cancel_right]; exact hv.le⟩).not_gt (lt_add_of_pos_right _ hf)

end SAP.Quantitative.Cutoff
