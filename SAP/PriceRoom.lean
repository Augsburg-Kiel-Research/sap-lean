/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceGraph

@[expose] public section

/-! Loss of clearance upon retaining all incident endpoints. -/
namespace SAP.Quantitative.Price
open Finset Cutoff Position Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] (P : Classes ι) (T : Finset ι)

def live (i : ι) := P.marks i ∩ T
def limit (i : ι) := if h : (live P T i).Nonempty then (live P T i).inf' h P.residual
  else P.X.capacity
variable {P T} {δ : ℝ} {y : ι → ℝ} {D : ι → Bool} {i j : ι}

theorem upper (h : i ∈ live P T j) : limit P T j ≤ P.residual i := by
  rw [limit,dite_eq_left (show (live P T j).Nonempty from ⟨i,h⟩)]
  exact inf'_le _ h

theorem attained (h : (live P T j).Nonempty) :
    ∃ i ∈ live P T j, P.residual i = limit P T j := by
  rw [limit,dite_eq_left h]
  exact (exists_mem_eq_inf' h _).imp fun _ h => ⟨h.1,h.2.symm⟩

theorem lower (h : (live P T j).Nonempty) : P.room j ≤ limit P T j := by
  obtain ⟨i,hi,e⟩ := attained h
  exact e ▸ P.minimum (mem_inter.mp hi).1

theorem partners (hd : Precision δ) (hj : j ∈ (graph P y D δ).J) :
    (live P (graph P y D δ).H j).Nonempty ∧
    (1-δ)*limit P (graph P y D δ).H j ≤ (P.X.height j:ℝ) := by
  obtain ⟨a,hs,i,hi,ha,h⟩ := (graph P y D δ).right_end hj
  obtain ⟨hm,hc⟩ := partner hd hi ha hs h
  have he : i ∈ live P (graph P y D δ).H j := mem_inter.mpr ⟨hm,hi⟩
  exact ⟨⟨i,he⟩,(mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (upper he))
    (by linarith only [hd.hi] : 0 ≤ 1-δ)).trans hc⟩

theorem bounds (hd : Precision δ) (hy : P.X.Fits P.s y) (hs : Sides P y D)
    (hj : j ∈ (graph P y D δ).J) :
    let u := limit P (graph P y D δ).H j
    0 ≤ inward P.X y (D j) j ∧ inward P.X y (D j) j + P.X.height j ≤ u ∧
    (u:ℝ) ≤ 101/100*P.X.height j ∧
    inward P.X y (D j) j < (unit 3999:ℝ)*P.X.height j := by
  obtain ⟨a,ha,_⟩ := (graph P y D δ).right_end hj
  obtain ⟨ht,_,hb⟩ := mem_right ha
  have hn := (mem_filter.mp ht).1
  obtain ⟨hne,hp⟩ := partners hd hj
  let u := limit P (graph P y D δ).H j
  have hr : (P.room j:ℝ) ≤ u := Rat.cast_le.mpr (lower hne)
  have he := (inward_fits hy (D j)).bottom j (sub_near P hn)
  have h0 := Rat.cast_pos (K := ℝ) |>.mpr (P.X.pos j)
  have hl := (hs.range _ hn).trans hr
  have hu : 0 ≤ (u:ℝ) := (add_nonneg he h0.le).trans hl
  have hq : (u:ℝ) ≤ 101/100*P.X.height j := by
    change (1-δ)*(u:ℝ) ≤ _ at hp
    linarith only [mul_le_mul_of_nonneg_right hd.hi hu,hp,h0]
  refine ⟨he,hl,hq,hb.trans_le ?_⟩
  have h : (unit 3999:ℝ) = (unit 4000:ℝ)*2 := by
    rw [show 4000 = 3999+1 by rfl,unit_add,Rat.cast_mul]
    norm_num [show unit 1 = 1/2 by norm_num [unit]]
    ring
  rw [h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hr,hq,h0])
    (Rat.cast_pos.mpr (unit_pos _)).le

def fineδ : ℝ := 1/2^39
def coarseδ : ℝ := 1/2^10

theorem fine_precision : Precision fineδ := ⟨le_rfl,by norm_num [fineδ]⟩
theorem coarse_precision : Precision coarseδ := ⟨by norm_num [coarseδ],le_rfl⟩

theorem slack (hj : j ∈ (graph P y D fineδ).J) :
    (limit P (graph P y D fineδ).H j:ℝ) - P.X.height j ≤ 1/2^38*(P.X.height j:ℝ) := by
  have h := (partners fine_precision hj).2
  unfold fineδ at h ⊢
  linarith only [h,P.X.height_pos j]

end
end SAP.Quantitative.Price
