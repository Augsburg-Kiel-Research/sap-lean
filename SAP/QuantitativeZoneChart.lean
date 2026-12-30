/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeHistoryCompare

@[expose] public section

/-!
# Coordinates inside one oriented zone

The release of a job is either the origin or one of the explicit
row heights measured from that origin. The list of all possible
releases therefore has linear size per guess of the two points.
-/
namespace SAP.Quantitative.Trim.Zone
open Finset Rows
variable {ι : Type} (X : Instance ι) (a : Answer ι) (p q : ℚ) (d : Zone)

def extent : Zone → ℚ
  | left => p
  | middleUp | middleDown => q - p
  | right => X.capacity - q

def base (i : ι) : ℚ :=
  if d.forward then max 0 (lower X a i - d.origin p q)
  else max 0 (d.origin p q - upper X a i)

def localY (y : ι → ℝ) (i : ι) : ℝ :=
  if d.forward then y i - d.origin p q else d.origin p q - (y i + X.height i)

def coord (z : ℚ) := if d.forward then d.origin p q + z else d.origin p q - z

def values [Fintype ι] := insert 0 (univ.image fun i =>
  if d.forward then X.height i - d.origin p q
  else d.origin p q - (X.capacity - X.height i))

variable {X a p q d} {y : ι → ℝ} {i : ι} {s : Finset ι} {z : ℚ}

theorem size (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ X.capacity) :
    extent X p q d ≤ X.capacity := by
  cases d <;> simp only [extent] <;> linarith only [hp,hpq,hq]

theorem near_le : 0 ≤ base X a p q d i := by
  unfold base; split <;> exact le_max_left _ _

theorem reach_le : reach X a p q i d ≤ extent X p q d := by
  cases d
  · exact sub_le_self _ (Rows.limits X a i).1
  · exact sub_le_sub_right (min_le_left _ _) _
  · exact sub_le_sub_left (le_max_left _ _) _
  · exact sub_le_sub_right (Rows.limits X a i).2 _

theorem release_mem [Fintype ι] (ha : Flush X a) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ X.capacity) : base X a p q d i ∈ values X p q d := by
  let o := d.origin p q
  have ho : 0 ≤ o ∧ o ≤ X.capacity := by
    unfold o
    cases d <;> simp only [origin] <;> constructor <;> linarith only [hp,hpq,hq]
  by_cases hn : base X a p q d i = 0
  · exact mem_insert.mpr (Or.inl hn)
  apply mem_insert_of_mem
  simp only [base] at hn ⊢
  split at hn
  next hd =>
    rw [ite_eq_left hd,max_eq_right (le_of_not_ge (fun h => hn (max_eq_left h)))]
    have hh : lower X a i ∈ insert 0
        ((a.tasks.filter (fun j => X.Meet i j ∧ a.addr j = 0)).image X.height) := max'_mem _ _
    rcases mem_insert.mp hh with he|he
    · exact (hn (max_eq_left (sub_nonpos.mpr (he.le.trans ho.1)))).elim
    obtain ⟨j,_,hj⟩ := mem_image.mp he
    exact mem_image.mpr ⟨j,mem_univ _,by rw [ite_eq_left hd,hj]⟩
  next hd =>
    rw [ite_eq_right hd,max_eq_right (le_of_not_ge (fun h => hn (max_eq_left h)))]
    have hh : upper X a i ∈ insert X.capacity
        ((a.tasks.filter (fun j => X.Meet i j ∧ a.addr j ≠ 0)).image a.addr) := min'_mem _ _
    rcases mem_insert.mp hh with he|he
    · exact (hn (max_eq_left (sub_nonpos.mpr (ho.2.trans he.ge)))).elim
    obtain ⟨j,hj,hj'⟩ := mem_image.mp he
    obtain ⟨hj,_,he⟩ := mem_filter.mp hj
    have hh := (ha.edges j hj).resolve_left he
    exact mem_image.mpr ⟨j,mem_univ _,by rw [ite_eq_right hd,← hj',← hh,add_sub_cancel_right]⟩

theorem window (h : base X a p q d i ≤ z) (g : z ≤ reach X a p q i d) :
    lower X a i ≤ coord p q d z ∧ coord p q d z ≤ upper X a i := by
  cases d <;> simp only [base,forward,coord,origin,reach,Bool.false_eq_true,ite_true,
    ite_false,max_le_iff] at h g ⊢
  · constructor <;> linarith only [h.2,g]
  · constructor <;> linarith only [h.2,g,min_le_right q (upper X a i)]
  · constructor <;> linarith only [h.2,g,le_max_right p (lower X a i)]
  · constructor <;> linarith only [h.2,g]

theorem inside_window (hi : In X a y p q d i)
    (hr : (lower X a i:ℝ) ≤ y i ∧ y i + X.height i ≤ upper X a i) :
    (base X a p q d i:ℝ) ≤ localY X p q d y i ∧
      localY X p q d y i + X.height i ≤ reach X a p q i d := by
  have hh := limits hi hr
  dsimp only at hh
  unfold base localY
  split <;> rename_i hd
  · rw [ite_eq_left hd] at hh
    simp only [Rat.cast_max,Rat.cast_zero,Rat.cast_sub,max_le_iff]
    exact ⟨⟨by linarith only [hh.1],by linarith only [hr.1]⟩,by linarith only [hh.2]⟩
  · rw [ite_eq_right hd] at hh
    simp only [Rat.cast_max,Rat.cast_zero,Rat.cast_sub,max_le_iff]
    exact ⟨⟨by linarith only [hh.2],by linarith only [hr.2]⟩,by linarith only [hh.1]⟩

theorem local_windows (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ X.capacity)
    (h : Windows.InWindows X (lower X a) (upper X a) s y)
    (hz : ∀ i ∈ s, In X a y p q d i) :
    Windows.InWindows X (base X a p q d) (fun i => reach X a p q i d) s (localY X p q d y) := by
  have hw (i : ι) (hi : i ∈ s) := inside_window (hz _ hi) (h.range _ hi)
  refine ⟨⟨fun i hi => (Rat.cast_nonneg.mpr near_le).trans (hw _ hi).1,
    fun i hi => (hw _ hi).2.trans (Rat.cast_le.mpr (reach_le.trans (size hp hpq hq))),?_⟩,hw⟩
  intro i hi j hj ne hm
  have he := h.fits.sep _ hi _ hj ne hm
  unfold localY
  split
  · rcases he with he|he
    · left; linarith only [he]
    · right; linarith only [he]
  · rcases he with he|he
    · right; linarith only [he]
    · left; linarith only [he]

end SAP.Quantitative.Trim.Zone
