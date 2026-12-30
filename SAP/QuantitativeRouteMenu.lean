/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRouteProfile

@[expose] public section

/-!
# A finite menu independent of both rows

There are at most two explicit tasks per slot, and each stacked
address is zero or an input height. An announcement needs just
zero or capacity minus the sum of at most two input heights. Thus
neither the explicit tasks nor the reference rows are parameters
of the algorithm.
-/
namespace SAP.Quantitative.Path.Sweep
open Finset Cells Rows
attribute [local irreducible] search
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι} {m : ℕ}
    (T : Schedule X m) (ok : ι → Bool)

def heights (X : Instance ι) := insert 0 (univ.image X.height)

def positions (X : Instance ι) :=
  (univ ×ˢ heights X).image (fun p : ι × ℚ => toLex p)

def widths (X : Instance ι) := insert 0
  ((heights X ×ˢ heights X).image (fun p => X.capacity - (p.1+p.2)))

def optimize := search T ok (positions X) (widths X)

theorem sizes (X : Instance ι) :
    (positions X).card ≤ Fintype.card ι * (Fintype.card ι + 1) ∧
    (widths X).card ≤ (Fintype.card ι + 1)^2 + 1 := by
  have hc : (heights X).card ≤ Fintype.card ι+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans_eq card_univ) _)
  constructor
  · apply card_image_le.trans
    rw [card_product,card_univ]
    exact Nat.mul_le_mul_left _ hc
  · apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply card_image_le.trans
    rw [card_product,pow_two]
    exact Nat.mul_le_mul hc hc

omit [LinearOrder ι] in
theorem height_sum (X : Instance ι) {s : Finset ι} (hs : s.card ≤ 2) :
    ∃ a ∈ heights X, ∃ b ∈ heights X, a+b = s.sum X.height := by
  classical
  have hz : 0 ∈ heights X := mem_insert_self _ _
  have hh (i : ι) : X.height i ∈ heights X :=
    mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  by_cases hn : s.Nonempty
  · obtain ⟨i,hi⟩ := hn
    rw [← add_sum_erase _ X.height hi]
    refine ⟨_,hh i,(s.erase i).sum X.height,?_,rfl⟩
    have hc : (s.erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
    by_cases h : (s.erase i).Nonempty
    · obtain ⟨j,hj⟩ := h
      rw [show s.erase i = {j} from eq_singleton_iff_unique_mem.mpr
        ⟨hj,fun k hk => card_le_one.mp hc k hk j hj⟩,sum_singleton]
      exact hh j
    · rwa [not_nonempty_iff_eq_empty.mp h,sum_empty]
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact ⟨0,hz,0,hz,add_zero _⟩

omit [LinearOrder ι] in
theorem width_mem {r : Answer ι} (hr : ∀ t, (Rows.live X r t).card ≤ 2) (i : ι) :
    width X r i ∈ widths X := by
  obtain ⟨t,_,he⟩ := width_attained X r i
  obtain ⟨a,ha,b,hb,h⟩ := height_sum X (hr t)
  rw [← he,slack,← h]
  exact mem_insert_of_mem (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)

omit [Fintype ι] [LinearOrder ι] in
theorem few {r : Answer ι} (hr : ∀ t, (Rows.live X r t).card ≤ 2) (t : ℕ) :
    (current T r.tasks t).card ≤ 2 := by
  by_cases hn : (current T r.tasks t).Nonempty
  · obtain ⟨i,hi,he⟩ := exists_max_image _ T.first hn
    apply (card_le_card _).trans (hr (X.start i))
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨h₁,(T.starts j i).mp
      ⟨he j hj,(mem_filter.mp hi).2.1.trans h₂.2⟩⟩
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]; omega

theorem optimize_valid : X.Valid (optimize T ok) := by
  have h : Plan T ok (positions X) (widths X) Instance.skip (fun _ => 0) := by
    refine ⟨X.skip_valid,fun _ _ => ⟨mem_insert_self _ _,le_rfl,X.cap_pos.le⟩,?_,?_,?_,?_⟩ <;>
      simp [Instance.skip,current]
  exact search_valid h.route

theorem stack_explicit {a : Answer ι} (ha : Flush X a)
    (ht : ∀ i ∈ a.tasks, ok i = false) :
    ExplicitRows T ok (positions X) (stack X a) := by
  refine ⟨ha.stacked,?_,ht,fun t _ => few T (r := a) (fun u =>
    ha.two (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)) t⟩
  intro i _
  refine mem_image.mpr ⟨(i,(stack X a).addr i),mem_product.mpr ⟨mem_univ _,?_⟩,rfl⟩
  rcases stack_source X a i with h | ⟨_,j,_,_,_,h⟩
  · rw [h]; exact mem_insert_self _ _
  · rw [h]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))

theorem stack_bound {a r : Answer ι} {s : Finset ι} (ha : Flush X a) (hr : Flush X r)
    (ht : ∀ i ∈ a.tasks, ok i = false) (hp : ∀ i ∈ s, ok i)
    (h : Load X r s) (ho : Bands.Offered X r (stack X a) s)
    (hh : ∀ i ∈ s, width X r i < 4*X.height i) :
    X.value a.tasks + X.value s/23 ≤ X.value (optimize T ok).tasks := by
  exact profile_bound (a := stack X a) (stack_explicit T ok ha ht) h ho hp (mem_insert_self _ _)
    (fun i _ => width_mem (fun t => hr.two (filter_subset _ _)
      (fun _ hi => (mem_filter.mp hi).2)) i) hh

end SAP.Quantitative.Path.Sweep
