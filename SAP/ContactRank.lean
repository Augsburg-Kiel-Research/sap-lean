/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ContactGrid

@[expose] public section

/-! Only the length of an increasing contact chain is needed for listing
addresses. It can be much smaller than the longest undirected path. -/
namespace SAP.Contact
open Finset Explicit

variable {ι : Type} (R : ι → ι → Prop)

inductive Chain : ι → ℕ → Prop where
  | start (i : ι) : Chain i 0
  | next {i j : ι} {n : ℕ} (p : Chain i n) (edge : R i j) : Chain j (n+1)

def Short (K : ℕ) := ∀ i n, Chain R i n → n ≤ K

theorem ranking {K : ℕ} (h : Short R K) :
    ∃ r : ι → ℕ, (∀ i, r i ≤ K) ∧ ∀ i j, R i j → r i < r j := by
  classical
  let paths (i : ι) := (range (K+1)).filter (Chain R i)
  have ne (i : ι) : (paths i).Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Chain.start i⟩⟩
  let r (i : ι) := (paths i).max' (ne i)
  have p (i : ι) : Chain R i (r i) := (mem_filter.mp (max'_mem _ (ne i))).2
  refine ⟨r,fun i => h i _ (p i),?_⟩
  intro i j e
  have he := (p i).next e
  exact le_max' (paths j) (r i+1) (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (h _ _ he)),he⟩)

variable (X : Instance ι) (s : Finset ι) (y : ι → ℝ) (τ : ℚ)

def edge (i j : ι) := i ∈ s ∧ j ∈ s ∧ X.Meet i j ∧
  (1-(τ:ℝ)/2)*y j ≤ y i+X.height i ∧ y i+X.height i ≤ y j

variable {X s y τ} {i j : ι} {K : ℕ}

theorem increases (h : edge X s y τ i j) : y i < y j :=
  (lt_add_of_pos_right _ (X.height_pos i)).trans_le h.2.2.2.2

theorem simple (p : Chain (edge X s y τ) i K) (hi : i ∈ s) :
    ∃ l : List ι, l.length = K+1 ∧ (∀ j ∈ l, j ∈ s ∧ y j ≤ y i) ∧
      l.Pairwise (fun i j => y i > y j) ∧ (i :: l.tail).IsChain (fun j k => edge X s y τ k j) ∧
      i :: l.tail = l := by
  induction p with
  | start i =>
    exact ⟨[i],rfl,by simpa using hi,by simp,by simp,rfl⟩
  | @next i j k p e ih =>
    obtain ⟨l,hl,mem,ord,ch,eq⟩ := ih e.1
    have lt := increases e
    refine ⟨j::l,by simp [hl],?_,List.pairwise_cons.mpr ⟨?_,ord⟩,?_,rfl⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨hi,le_rfl⟩
      · exact ⟨(mem _ ha).1,(mem _ ha).2.trans lt.le⟩
    · exact fun a ha => (mem a ha).2.trans_lt lt
    · change (j::l).IsChain _
      exact congrArg (List.cons j) eq ▸ List.isChain_cons_cons.mpr ⟨e,ch⟩

theorem finite : Short (edge X s y τ) s.card := by
  classical
  intro i k p
  by_cases hi : i ∈ s
  · obtain ⟨l,hl,h,ord,_⟩ := simple p hi
    have hn : l.Nodup := ord.imp (fun lt eq => (ne_of_gt lt) (congrArg y eq))
    have hc : l.toFinset.card ≤ s.card := card_le_card (fun j hj => (h j (List.mem_toFinset.mp hj)).1)
    rw [List.toFinset_card_of_nodup hn,hl] at hc
    omega
  · cases p with
    | start => omega
    | next _ e => exact (hi e.2.1).elim

end SAP.Contact
