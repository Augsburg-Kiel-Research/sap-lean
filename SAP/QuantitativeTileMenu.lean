/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTileTable
public import SAP.CutMenu

@[expose] public section

/-!
# Finite menus for bounded blocks

Guess the two time boundaries, the explicit labels and the row bit
of each label. The final feasibility test uses rational comparisons.
The local algorithm is arbitrary and can also depend on a guessed cut.
-/
namespace SAP.Quantitative.Tile
open Finset Rows
variable {ι : Type} [LinearOrder ι] (X : Instance ι)

def legal (a : Answer ι) :=
  (∀ i ∈ a.tasks, 0 ≤ a.addr i) ∧
  (∀ i ∈ a.tasks, a.addr i + X.height i ≤ X.capacity) ∧
  (∀ i ∈ a.tasks, ∀ j ∈ a.tasks, i ≠ j → X.Meet i j →
    a.addr i + X.height i ≤ a.addr j ∨ a.addr j + X.height j ≤ a.addr i)

instance (a : Answer ι) : Decidable (legal X a) := by unfold legal; infer_instance

omit [LinearOrder ι] in
theorem legal_iff (a : Answer ι) : legal X a ↔ X.Valid a := by
  constructor
  · rintro ⟨hl,hu,hs⟩
    exact ⟨fun i hi => Rat.cast_nonneg.mpr (hl i hi),fun i hi => by
      exact_mod_cast hu i hi,fun i hi j hj ne hm => by exact_mod_cast hs i hi j hj ne hm⟩
  · intro h
    exact ⟨fun i hi => Rat.cast_nonneg.mp (h.bottom i hi),
      fun i hi => by exact_mod_cast h.top i hi,fun i hi j hj ne hm => by
        exact_mod_cast h.sep i hi j hj ne hm⟩

instance (t : Tile ι) : Decidable (Sound X t) :=
  decidable_of_iff (t.l < t.r ∧ legal X t.a ∧
    ∀ i ∈ t.a.tasks, X.start i < t.r ∧ t.l < X.stop i)
    ⟨fun h => ⟨h.1,(legal_iff X _).mp h.2.1,h.2.2⟩,
      fun h => ⟨h.lt,(legal_iff X _).mpr h.valid,h.meet⟩⟩

def rows (s v : Finset ι) : Answer ι :=
  ⟨s,fun i => if i ∈ v then 0 else X.capacity - X.height i⟩

def crossing (s : Finset ι) (l r : ℚ) :=
  s.filter (fun i => X.start i < r ∧ l < X.stop i)

def inner (s : Finset ι) (l r : ℚ) :=
  s.filter (fun i => l ≤ X.start i ∧ X.stop i ≤ r)

def floorSet (a : Answer ι) (l r : ℚ) :=
  (crossing X a.tasks l r).filter (fun i => a.addr i = 0)

def segment (a : Answer ι) (l r : ℚ) :=
  rows X (crossing X a.tasks l r) (floorSet X a l r)

variable [Fintype ι]

def ends := insert 0 ((univ.image X.start) ∪ (univ.image X.stop))

def boundaries := (ends X).sort (· ≤ ·)

abbrev Run (ι : Type) := ℚ → ℚ → Answer ι → Answer ι

def guesses (k : ℕ) := Dissection.subsets (univ.sort (· ≤ ·) : List ι) k

def raw (k : ℕ) (g : Run ι) := (boundaries X).flatMap fun l =>
  (boundaries X).flatMap fun r => (guesses (ι := ι) k).flatMap fun s =>
    (guesses (ι := ι) k).map fun v => Tile.mk l r (g l r (rows X s v))

def menu (k : ℕ) (g : Run ι) := (raw X k g).filter (fun t => decide (Sound X t))

def run (k : ℕ) (g : Run ι) := solve X (menu X k g) (ends X).card

theorem menu_size (k : ℕ) (g : Run ι) :
    (menu X k g).length ≤ (ends X).card^2 * (Fintype.card ι+1)^(2*k) := by
  apply List.length_filter_le _ _ |>.trans
  simp only [raw,guesses,boundaries,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat,Dissection.subsets_length,length_sort,card_univ]
  rw [mul_comm 2 k,pow_mul,sq,sq]
  apply le_of_eq
  ring

theorem menu_sound (k : ℕ) (g : Run ι) : ∀ t ∈ menu X k g, Sound X t :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

theorem run_valid (k : ℕ) (g : Run ι) : X.Valid (run X k g) :=
  solve_valid (menu_sound _ _ _) _

variable {X} {a : Answer ι} {l r : ℚ} {i : ι} {k : ℕ}

omit [Fintype ι] in
theorem segment_addr (h : Flush X a) (hi : i ∈ (segment X a l r).tasks) :
    (segment X a l r).addr i = a.addr i := by
  simp only [segment,rows,floorSet,mem_filter,show i ∈ crossing X a.tasks l r from hi,
    true_and]
  rcases h.edges _ (mem_filter.mp hi).1 with hz | he
  · simp [hz]
  · split <;> linarith

omit [Fintype ι] in
theorem segment_flush (h : Flush X a) : Flush X (segment X a l r) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [segment_addr h hi]
    exact h.valid.bottom i (mem_filter.mp hi).1
  · intro i hi
    rw [segment_addr h hi]
    exact h.valid.top i (mem_filter.mp hi).1
  · intro i hi j hj ne hm
    rw [segment_addr h hi,segment_addr h hj]
    exact h.valid.sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne hm
  · intro i hi
    rw [segment_addr h hi]
    exact h.edges i (mem_filter.mp hi).1

theorem guesses_mem {s : Finset ι} (h : s.card ≤ k) : s ∈ guesses k :=
  Dissection.subsets_complete (fun _ _ => (mem_sort _).mpr (mem_univ _)) h

theorem menu_mem (g : Run ι) (hl : l ∈ ends X) (hr : r ∈ ends X)
    (hk : (crossing X a.tasks l r).card ≤ k)
    (hs : Sound X ⟨l,r,g l r (segment X a l r)⟩) :
    Tile.mk l r (g l r (segment X a l r)) ∈ menu X k g := by
  have hc : (floorSet X a l r).card ≤ k := (card_filter_le _ _).trans hk
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨l,(mem_sort _).mpr hl,
    List.mem_flatMap.mpr ⟨r,(mem_sort _).mpr hr,List.mem_flatMap.mpr
      ⟨_,guesses_mem hk,List.mem_map.mpr ⟨_,guesses_mem hc,rfl⟩⟩⟩⟩,decide_eq_true hs⟩

end SAP.Quantitative.Tile
