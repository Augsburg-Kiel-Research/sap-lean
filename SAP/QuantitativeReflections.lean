/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeMasks

@[expose] public section

/-!
# Comparisons exposing a constant share of the exceptional tasks

The first comparison flips all the rows at once. The second uses
a linear list of pairwise independent reflections after each periodic cut.
-/
namespace SAP.Quantitative.Rows
open Finset Cells
variable {ι : Type} [LinearOrder ι]
    (X : Instance ι) (rows : Answer ι) (s : Finset ι)

def plain (c : Bool) :=
  s.filter (fun i => ∀ j ∈ rows.tasks, X.Meet i j →
    (reflectStack X rows c).addr j + X.height j ≤ X.capacity - width X rows i)

variable {X rows s}

theorem plain_cover (hr : Flush X rows) (hi : ∀ i ∈ s, ¬ Opposite X rows i) :
    X.value s ≤ X.value (plain X rows s true) + X.value (plain X rows s false) := by
  unfold plain Instance.value
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i hm
  obtain ⟨c,hc⟩ := reflectStack_clear hr (hi i hm)
  cases c <;> rw [ite_eq_left hc] <;> split <;> linarith only [X.profit_nonneg i]

theorem plain_trial (hr : Flush X rows) (hd : Disjoint rows.tasks s)
    (hi : ∀ i ∈ s, ¬ Opposite X rows i) :
    ∃ (a : Answer ι) (u : Finset ι), a ∈ [reflectStack X rows true, reflectStack X rows false] ∧
      X.Valid a ∧ a.tasks = rows.tasks ∧ u ⊆ s ∧
      Bands.Offered X rows a u ∧ X.value s ≤ 2*X.value u := by
  have he := plain_cover hr hi
  have ex : ∃ c : Bool, X.value s ≤ 2*X.value (plain X rows s c) := by
    rcases le_total (X.value (plain X rows s true)) (X.value (plain X rows s false)) with h | h
    · exact ⟨false,by linarith⟩
    · exact ⟨true,by linarith⟩
  obtain ⟨c,hc⟩ := ex
  exact ⟨reflectStack X rows c,_,by cases c <;> simp,(reflectStack_valid hr c).1,rfl,filter_subset _ _,
    ⟨hd.mono_right (filter_subset _ _),fun _ h => (mem_filter.mp h).2⟩,hc⟩

namespace Long

def menu (X : Instance ι) (rows : Answer ι) (K : ℕ) :=
  [reflectStack X rows true,reflectStack X rows false] ++
    (List.range K).flatMap fun p => (colors (p+rows.tasks.card+1)).map (trial X rows K p)

theorem menu_length (K : ℕ) : (menu X rows K).length ≤ 2 + K*(4*(K+rows.tasks.card+1)) := by
  have bound (l : List ℕ) (hl : ∀ p ∈ l, p < K) :
      (l.flatMap fun p => (colors (p+rows.tasks.card+1)).map (trial X rows K p)).length ≤
        l.length * (4*(K+rows.tasks.card+1)) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have h := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      have hc := (colors_length (Nat.succ_pos (p+rows.tasks.card))).2
      rw [Nat.succ_eq_add_one] at hc
      have hp := hl p List.mem_cons_self
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      omega
  have he := bound (List.range K) (fun _ hi => List.mem_range.mp hi)
  rw [List.length_range] at he
  rw [menu,List.length_append]
  exact Nat.add_le_add_left he _

theorem menu_valid (hr : Flush X rows) (K : ℕ) {a : Answer ι} (ha : a ∈ menu X rows K) :
    X.Valid a ∧ a.tasks ⊆ rows.tasks := by
  rcases List.mem_append.mp ha with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact ⟨(reflectStack_valid hr true).1,Subset.refl _⟩
    · exact ⟨(reflectStack_valid hr false).1,Subset.refl _⟩
  obtain ⟨p,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
  exact ⟨valid hr K p c,filter_subset _ _⟩

theorem sum_mono {α : Type} (l : List α) (f g : α → ℚ) (h : ∀ i, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => simp only [List.map_cons,List.sum_cons]; exact add_le_add (h i) ih

omit [LinearOrder ι] in
theorem sum_swap {α : Type} (l : List α) (s : Finset ι) (f : α → ι → ℚ) :
    (l.map fun c => ∑ i ∈ s, f c i).sum = ∑ i ∈ s, (l.map fun c => f c i).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

variable {K : ℕ}

theorem expected (hr : Flush X rows) (hK : 0 < K) (p : ℕ) {i : ι}
    (ht : K+3 < (touched X rows i).card) (ho : Opposite X rows i) :
    let l := colors (p+rows.tasks.card+1)
    (l.length:ℚ)*(X.profit i/4) ≤
      (l.map fun c => if Clear X rows K p c i then X.profit i else 0).sum := by
  obtain ⟨j,k,hl,hu,hn⟩ := ho
  have hne := different hr hK p ht hl hu (fun h => hn (by rw [h]))
  dsimp only
  rw [← pair_average hne (decide (rows.addr j = 0)) (decide (rows.addr k = 0))]
  apply sum_mono
  intro c
  split
  next hj =>
    split
    next hk => rw [ite_eq_left (clear_of hr c hl hu hj hk)]
    next => split <;> first | exact X.profit_nonneg i | exact le_rfl
  next => split <;> first | exact X.profit_nonneg i | exact le_rfl

theorem coloring (hr : Flush X rows) (hK : 0 < K) (p : ℕ)
    (ht : ∀ i ∈ s, K+3 < (touched X rows i).card) (ho : ∀ i ∈ s, Opposite X rows i) :
    ∃ c ∈ colors (p+rows.tasks.card+1),
      X.value s ≤ 4*X.value (s.filter (Clear X rows K p c)) := by
  let l := colors (p+rows.tasks.card+1)
  have hn : l ≠ [] := List.ne_nil_of_length_pos (colors_length (Nat.succ_pos _)).1
  let score (c : Color rows p) := X.value (s.filter (Clear X rows K p c))
  have hv : (l.map (fun _ => X.value s/4)).sum ≤ (l.map score).sum := by
    unfold score Instance.value
    simp only [sum_filter,List.map_const', List.sum_replicate,nsmul_eq_mul]
    rw [sum_swap,div_eq_mul_inv, sum_mul,mul_sum]
    apply sum_le_sum; intro i hi; rw [← div_eq_mul_inv]; exact expected hr hK p (ht i hi) (ho i hi)
  obtain ⟨c,hc,he⟩ := List.exists_le_of_sum_le hn _ _ hv
  refine ⟨c,hc,?_⟩
  change X.value s ≤ 4*score c
  linarith only [he]

theorem comparison (hr : Flush X rows) (hd : Disjoint rows.tasks s) (hK : 0 < K)
    (ht : ∀ i ∈ s, K+3 < (touched X rows i).card) (ho : ∀ i ∈ s, Opposite X rows i) :
    ∃ (a : Answer ι) (u : Finset ι), a ∈ menu X rows K ∧ X.Valid a ∧ a.tasks ⊆ rows.tasks ∧ u ⊆ s ∧
      Bands.Offered X rows a u ∧ X.value s ≤ 4*X.value u ∧
      ((K:ℚ)-1)*X.value rows.tasks ≤ (K:ℚ)*X.value a.tasks := by
  obtain ⟨p,hp',hp⟩ := cheapest X rows hK
  obtain ⟨c,hm,hc⟩ := coloring hr hK p ht ho
  have sub : (trial X rows K p c).tasks ⊆ rows.tasks := filter_subset _ _
  have sub' : s.filter (Clear X rows K p c) ⊆ s := filter_subset _ _
  exact ⟨_,_,List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
    ⟨p,List.mem_range.mpr (mem_range.mp hp'),List.mem_map.mpr ⟨c,hm,rfl⟩⟩)),valid hr K p c,sub,sub',
    ⟨hd.mono sub sub',fun _ hi => (mem_filter.mp hi).2⟩,hc,hp⟩

end Long
end SAP.Quantitative.Rows
