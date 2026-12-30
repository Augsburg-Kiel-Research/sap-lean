/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRouteEncode
public import SAP.QuantitativeFixedRows

@[expose] public section

/-!
# Transferring an unknown profile to a path

At each slot announce the largest depth of a live comparison task.
The announcements need not identify the original profile. They
respect the explicit placement, and each required depth is reached
at its old minimum. This last assertion uses the start-event witness.
-/
namespace SAP.Quantitative.Path.Sweep
open Finset Cells Rows
variable {ι : Type} [LinearOrder ι] {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (ok : ι → Bool) (items : Finset (Item ι)) (levels : Finset ℚ)
    (a r : Answer ι) (s : Finset ι)

def announce (t : ℕ) :=
  (insert 0 ((current T s t).image (width X r))).max' (insert_nonempty _ _)

structure ExplicitRows : Prop where
  valid : X.Valid a
  available : ∀ i ∈ a.tasks, item a i ∈ items
  restricted : ∀ i ∈ a.tasks, ok i = false
  few : ∀ t < m, (current T a.tasks t).card ≤ 2

omit [LinearOrder ι] in
theorem announcement (t : ℕ) :
    announce T r s t = 0 ∨
    ∃ i ∈ s, Here T i t ∧ width X r i = announce T r s t := by
  rcases mem_insert.mp (max'_mem (insert 0 ((current T s t).image (width X r)))
    (insert_nonempty _ _)) with h | h
  · exact Or.inl h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  exact Or.inr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,he⟩

omit [LinearOrder ι] in
theorem announce_nonneg (t : ℕ) : 0 ≤ announce T r s t :=
  le_max' _ _ (mem_insert_self _ _)

omit [LinearOrder ι] in
theorem event (i : ι) : ∃ j, Here T i (T.first j) ∧ slack X r (X.start j) = width X r i := by
  obtain ⟨t,ht,hm,he⟩ := lifetime_witness X r i
  rcases mem_insert.mp ht with rfl | ht
  · exact ⟨i,(T.starts i i).mpr hm,he⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  exact ⟨j,(T.starts i _).mpr hm,he⟩

variable {T ok items levels a r s} {i : ι} {t : ℕ}

omit [LinearOrder ι] in
theorem announce_at (hi : i ∈ s) (ha : Here T i t) :
    width X r i ≤ announce T r s t :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hi,ha⟩)))

omit [LinearOrder ι] in
theorem reaches (T : Schedule X m) (h : Load X r s) (hi : i ∈ s) :
    ∃ t < m, Here T i t ∧ announce T r s t = width X r i := by
  obtain ⟨j,hm,he⟩ := event T r i
  refine ⟨_,(T.length j).trans_lt (T.ends _),hm,le_antisymm ?_ (announce_at hi hm)⟩
  rcases announcement T r s (T.first j) with hz | ⟨q,_,hq,eq⟩
  · rw [hz]; exact (h.pos hi).le
  · rw [← eq,← he]
    exact width_slack X r q _ ((T.starts _ _).mp hq)

omit [LinearOrder ι] in
theorem ExplicitRows.plan (ha : ExplicitRows T ok items a)
    (ho : Bands.Offered X r a s) (hz : 0 ∈ levels)
    (hw : ∀ i ∈ s, width X r i ∈ levels) :
    Plan T ok items levels a (announce T r s) := by
  refine ⟨ha.valid,?_,ha.available,ha.restricted,ha.few,?_⟩
  · intro t _
    have hl := announce_nonneg T r s t
    rcases announcement T r s t with he | ⟨i,hi,_,he⟩
    · rw [he]; exact ⟨hz,le_rfl,X.cap_pos.le⟩
    · rw [← he] at hl ⊢
      exact ⟨hw _ hi,hl,Bands.width_upper X r i⟩
  · intro i hi t ht
    rcases announcement T r s t with he | ⟨j,hj,hc,he⟩
    · rw [he,sub_zero]
      have h := ha.valid.top i hi
      rwa [← Rat.cast_add,Rat.cast_le] at h
    · rw [← he]
      exact ho.2 j hj i hi (hc.meet ht)

theorem witnessed (T : Schedule X m) (items : Finset (Item ι)) (levels : Finset ℚ)
    (a : Answer ι) (h : Load X r s) (hp : ∀ i ∈ s, ok i)
    (hs : Dissection.Legal (Profile.Corners.OK X r) s) :
    (board T ok items levels).Witnessed (walk T a (announce T r s)) s (width X r) := by
  refine ⟨hp,fun _ hi => h.height hi,?_,?_,hs⟩
  · intro i hi e he hm
    obtain ⟨t,_,rfl⟩ := mem_image.mp he
    exact announce_at hi hm
  · intro i hi
    obtain ⟨t,ht,hm,he⟩ := reaches T h hi
    exact ⟨_,mem_image_of_mem (encode _ _ _) (mem_range.mpr ht),hm,he⟩

variable [Fintype ι]

theorem profile_bound (ha : ExplicitRows T ok items a)
    (h : Load X r s) (ho : Bands.Offered X r a s) (hp : ∀ i ∈ s, ok i)
    (hz : 0 ∈ levels) (hw : ∀ i ∈ s, width X r i ∈ levels)
    (hh : ∀ i ∈ s, width X r i < 4*X.height i) :
    X.value a.tasks + X.value s/23 ≤ X.value (search T ok items levels).tasks := by
  obtain ⟨u,hu,hv,hc,_,_⟩ := Profile.comparison h ha.valid ho hh
  have he := ho.restrict hu
  have hs := ha.plan he hz (fun i hi => hw i (hu hi))
  have hg := search_bound hs.route (witnessed T items levels a (h.restrict hu)
    (fun i hi => hp _ (hu hi)) (Profile.Corners.legal he hv))
  rw [hs.value] at hg
  linarith only [hg,hc]

end SAP.Quantitative.Path.Sweep
