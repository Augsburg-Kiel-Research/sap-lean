/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeAugment

@[expose] public section

/-!
# Maximal lifetimes in a two-row packing

The spine retains the largest label among equal lifetimes. Every other
task has exactly one neighbor, its parent on the spine. Only consecutive
spine tasks can intersect. These facts depend on the two-row packing,
independently of the density or relative heights of the tasks.
-/
namespace SAP.Quantitative.Rows
open Finset

variable {ι : Type} (X : Instance ι) (rows : Answer ι)

def Encloses (i j : ι) : Prop := X.start i ≤ X.start j ∧ X.stop j ≤ X.stop i

instance (i j : ι) : Decidable (Encloses X i j) := by unfold Encloses; infer_instance

def live (t : ℚ) := rows.tasks.filter (fun i => X.Active i t)

def slack (t : ℚ) := X.capacity - ∑ i ∈ live X rows t, X.height i

variable {X rows} {i j k : ι} {t : ℚ}

theorem Encloses.refl (X : Instance ι) (i : ι) : Encloses X i i := ⟨le_rfl,le_rfl⟩

theorem Encloses.trans (h : Encloses X i j) (h' : Encloses X j k) : Encloses X i k :=
  ⟨h.1.trans h'.1,h'.2.trans h.2⟩

theorem Encloses.active (h : Encloses X i j) (ha : X.Active j t) : X.Active i t :=
  ⟨h.1.trans ha.1,ha.2.trans_le h.2⟩

theorem Encloses.meet (h : Encloses X i j) : X.Meet i j :=
  X.meet_of_active (h.active (X.active_start j)) (X.active_start j)

theorem Flush.at_most_two (hr : Flush X rows)
    (hi : i ∈ rows.tasks) (hj : j ∈ rows.tasks) (hk : k ∈ rows.tasks)
    (hij : i ≠ j) (hjk : j ≠ k)
    (ai : X.Active i t) (aj : X.Active j t) (ak : X.Active k t) : i = k := by
  by_contra hik
  have a := hr.distinct hi hj hij (X.meet_of_active ai aj)
  have b := hr.distinct hj hk hjk (X.meet_of_active aj ak)
  have c := hr.distinct hi hk hik (X.meet_of_active ai ak)
  tauto

theorem Flush.leaf_neighbor (hr : Flush X rows) (hi : i ∈ rows.tasks)
    (hj : j ∈ rows.tasks) (hk : k ∈ rows.tasks) (hij : i ≠ j) (hjk : j ≠ k)
    (h : Encloses X i j) (hm : X.Meet j k) : i = k := by
  obtain ⟨_,aj,ak⟩ := X.meet_iff.mp hm
  exact hr.at_most_two hi hj hk hij hjk (h.active aj) aj ak

variable [LinearOrder ι]

theorem Flush.pair_live (hr : Flush X rows)
    (hi : i ∈ rows.tasks) (hj : j ∈ rows.tasks) (hij : i ≠ j)
    (ai : X.Active i t) (aj : X.Active j t) : live X rows t = {i,j} := by
  ext k
  rw [live,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hk,ak⟩
    by_cases hjk : j = k
    · exact Or.inr hjk.symm
    · exact Or.inl (hr.at_most_two hi hj hk hij hjk ai aj ak).symm
  · rintro (rfl | rfl)
    · exact ⟨hi,ai⟩
    · exact ⟨hj,aj⟩

theorem Flush.pair_slack (hr : Flush X rows)
    (hi : i ∈ rows.tasks) (hj : j ∈ rows.tasks) (hij : i ≠ j)
    (ai : X.Active i t) (aj : X.Active j t) :
    slack X rows t = X.capacity - (X.height i + X.height j) := by
  simp [slack,hr.pair_live hi hj hij ai aj,hij]

variable (X rows)

def priority (i : ι) := toLex (X.stop i - X.start i,i)

def Maximal (i : ι) : Prop :=
  ∀ j ∈ rows.tasks, Encloses X j i → priority X j ≤ priority X i

instance (i : ι) : Decidable (Maximal X rows i) := by unfold Maximal; infer_instance

def spine := rows.tasks.filter (Maximal X rows)

def leaves := rows.tasks \ spine X rows

variable {X rows}

theorem spine_mem (hi : i ∈ spine X rows) : i ∈ rows.tasks := (mem_filter.mp hi).1

theorem ancestor (hj : j ∈ rows.tasks) : ∃ i ∈ spine X rows, Encloses X i j := by
  let parents := rows.tasks.filter (fun i => Encloses X i j)
  have hn : parents.Nonempty := ⟨j,mem_filter.mpr ⟨hj,Encloses.refl _ _⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image parents (priority X) hn
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,he⟩
  intro k hk hk'
  exact hm k (mem_filter.mpr ⟨hk,hk'.trans he⟩)

theorem parent (hr : Flush X rows) (hj : j ∈ leaves X rows) :
    ∃ i ∈ spine X rows, i ≠ j ∧ Encloses X i j ∧
      (∀ k ∈ rows.tasks, j ≠ k → X.Meet j k → i = k) ∧
      ∀ t, X.Active j t → slack X rows t = X.capacity - (X.height i + X.height j) := by
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  obtain ⟨i,hi,he⟩ := ancestor (X := X) hj
  have ne : i ≠ j := fun h => hn (h ▸ hi)
  exact ⟨i,hi,ne,he,fun _ hk hne hm =>
    hr.leaf_neighbor (spine_mem hi) hj hk ne hne he hm,
    fun _ ha => hr.pair_slack (spine_mem hi) hj ne (he.active ha) ha⟩

theorem antichain (hi : i ∈ spine X rows) (hj : j ∈ spine X rows)
    (he : Encloses X i j) : i = j := by
  have ha := Prod.Lex.toLex_le_toLex'.mp ((mem_filter.mp hj).2 i (spine_mem hi) he)
  have hl : X.stop i - X.start i = X.stop j - X.start j := by
    have hu : X.stop i - X.start i ≤ X.stop j - X.start j := ha.1
    linarith only [hu,he.1,he.2]
  have rev : Encloses X j i := by constructor <;> linarith only [hl,he.1,he.2]
  have hb := Prod.Lex.toLex_le_toLex'.mp ((mem_filter.mp hi).2 j (spine_mem hj) rev)
  exact le_antisymm (ha.2 hl) (hb.2 hl.symm)

theorem order (hi : i ∈ spine X rows) (hj : j ∈ spine X rows) (hne : i ≠ j) :
    (X.start i < X.start j ∧ X.stop i < X.stop j) ∨
    (X.start j < X.start i ∧ X.stop j < X.stop i) := by
  rcases le_total (X.start i) (X.start j) with h | h
  · have hs : X.stop i < X.stop j := lt_of_not_ge
      (fun he => hne (antichain hi hj ⟨h,he⟩))
    exact Or.inl ⟨lt_of_not_ge (fun he => hne.symm (antichain hj hi ⟨he,hs.le⟩)),hs⟩
  · have hs : X.stop j < X.stop i := lt_of_not_ge
      (fun he => hne.symm (antichain hj hi ⟨h,he⟩))
    exact Or.inr ⟨lt_of_not_ge (fun he => hne (antichain hi hj ⟨he,hs.le⟩)),hs⟩

theorem consecutive (hr : Flush X rows) (hi : i ∈ spine X rows)
    (hj : j ∈ spine X rows) (hk : k ∈ spine X rows)
    (hij : X.start i < X.start j) (hjk : X.start j < X.start k) : ¬ X.Meet i k := by
  intro hm
  have ine : i ≠ j := fun h => hij.ne (congrArg X.start h)
  have jne : j ≠ k := fun h => hjk.ne (congrArg X.start h)
  have hs : X.stop i < X.stop j :=
    lt_of_not_ge (fun he => ine (antichain hi hj ⟨hij.le,he⟩))
  have ai : X.Active i (X.start k) := ⟨(hij.trans hjk).le,hm.2⟩
  have aj : X.Active j (X.start k) := ⟨hjk.le,hm.2.trans hs⟩
  have eq := hr.at_most_two (spine_mem hi) (spine_mem hj) (spine_mem hk) ine jne
    ai aj (X.active_start k)
  exact (hij.trans hjk).ne (congrArg X.start eq)

end SAP.Quantitative.Rows
