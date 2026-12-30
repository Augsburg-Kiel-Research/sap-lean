/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CutMenu

@[expose] public section

/-! A coordinate threshold on a list has at most one more trace than the
length of the list. We can enumerate all traces without choosing new
coordinates, including for thresholds in gaps and for strict comparisons. -/
namespace SAP.Dissection.Trace
open Finset
variable {α β σ : Type}

def pairs (f : α → β → σ) (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map (f x)

theorem count (f : α → β → σ) (xs : List α) (ys : List β) :
    (pairs f xs ys).length = xs.length * ys.length := by
  simp only [pairs,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]

theorem pair {f : α → β → σ} {xs : List α} {ys : List β} {x : α} {y : β}
    (hx : x ∈ xs) (hy : y ∈ ys) : f x y ∈ pairs f xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

variable [DecidableEq α] (L : List α)

def initial (f : α → ℚ) : List (Finset α) :=
  ∅ :: L.map fun i => L.toFinset.filter fun j => f j ≤ f i

theorem initial_count (f : α → ℚ) : (initial L f).length = L.length + 1 := by
  simp [initial]

theorem initial_complete (f : α → ℚ) (P : ℚ → Prop)
    (down : ∀ a b, a ≤ b → P b → P a) :
    ∃ t ∈ initial L f, ∀ i, i ∈ t ↔ i ∈ L ∧ P (f i) := by
  classical
  let s := L.toFinset.filter fun i => P (f i)
  by_cases ne : s.Nonempty
  · obtain ⟨j,hj,h⟩ := s.exists_max_image f ne
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    refine ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_toFinset.mp hj,rfl⟩),?_⟩
    intro i
    rw [mem_filter,List.mem_toFinset]
    exact and_congr_right fun hi => ⟨fun h => down _ _ h hp,fun e =>
      h _ (mem_filter.mpr ⟨List.mem_toFinset.mpr hi,e⟩)⟩
  · refine ⟨∅,List.mem_cons_self,fun i => ⟨fun h => False.elim (notMem_empty _ h),?_⟩⟩
    rintro ⟨hi,hp⟩
    exact (ne ⟨i,mem_filter.mpr ⟨List.mem_toFinset.mpr hi,hp⟩⟩).elim

def boxes (a b c d : α → ℚ) : List (Finset α) :=
  pairs (· ∩ ·) (pairs (· ∩ ·) (initial L a) (initial L b))
    (pairs (· ∩ ·) (initial L c) (initial L d))

theorem boxes_count (a b c d : α → ℚ) :
    (boxes L a b c d).length = (L.length+1)^4 := by
  simp only [boxes,count,initial_count]
  ring

theorem boxes_complete (a b c d : α → ℚ) (x y z w : ℚ) :
    ∃ t ∈ boxes L a b c d, ∀ i, i ∈ t ↔ i ∈ L ∧
      (a i ≤ x ∧ b i ≤ y) ∧ (c i ≤ z ∧ d i ≤ w) := by
  obtain ⟨A,ha,ea⟩ := initial_complete L a (· ≤ x) fun _ _ h k => h.trans k
  obtain ⟨B,hb,eb⟩ := initial_complete L b (· ≤ y) fun _ _ h k => h.trans k
  obtain ⟨C,hc,ec⟩ := initial_complete L c (· ≤ z) fun _ _ h k => h.trans k
  obtain ⟨D,hd,ed⟩ := initial_complete L d (· ≤ w) fun _ _ h k => h.trans k
  refine ⟨(A ∩ B) ∩ (C ∩ D),pair (pair ha hb) (pair hc hd),?_⟩
  intro i
  simp only [mem_inter,ea,eb,ec,ed]
  tauto

def unions (xs : List (Finset α)) (k : ℕ) :=
  (subsets xs k).map fun s => s.biUnion id

theorem unions_count (xs : List (Finset α)) (k : ℕ) :
    (unions xs k).length = (xs.length+1)^k := by
  rw [unions,List.length_map,subsets_length]

theorem unions_complete {xs : List (Finset α)} {k : ℕ} (ys : List β)
    (h : ys.length ≤ k) (P : β → α → Prop)
    (each : ∀ y, ∃ t ∈ xs, ∀ i, i ∈ t ↔ P y i) :
    ∃ t ∈ unions xs k, ∀ i, i ∈ t ↔ ∃ y ∈ ys, P y i := by
  choose T hT eq using each
  have ht := subsets_complete (xs := xs) (s := (ys.map T).toFinset) (k := k)
    (by intro t ht; obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hT y)
    ((List.toFinset_card_le _).trans (by rwa [List.length_map]))
  refine ⟨_,List.mem_map.mpr ⟨_,ht,rfl⟩,?_⟩
  intro i
  rw [mem_biUnion]
  constructor
  · rintro ⟨s,hs,hi⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact ⟨y,hy,(eq y i).mp hi⟩
  · rintro ⟨y,hy,hp⟩
    exact ⟨T y,List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩),(eq y i).mpr hp⟩

end SAP.Dissection.Trace
