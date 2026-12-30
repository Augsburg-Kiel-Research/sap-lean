/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ContactRound
public import SAP.Central

@[expose] public section

/-! Compact the large tasks only after listing positions on both edges.
Every lower-side top is a possible anchor. Upper-side tasks can only
move up, so compacting a large task downward cannot hurt them. -/
namespace SAP.Contact
open Finset Explicit Slit

def floors (S H : List ℚ) := 0 :: ((S.flatMap fun x => H.map (x+·)).filter (0 ≤ ·))

theorem floors_length (S H : List ℚ) : (floors S H).length ≤ S.length*H.length+1 := by
  rw [floors,List.length_cons]
  apply Nat.succ_le_succ
  apply (List.length_filter_le _ _).trans
  simp only [List.length_flatMap,List.length_map,List.map_const', List.sum_replicate_nat,le_refl]

variable {ι : Type} (X : Instance ι) (d : ℚ) (ids : List ι) (S : List ℚ) (q : ℕ)

def largeList := grid (floors S (ids.map X.height)) (eligible X d ids) q

theorem large_length : (largeList X d ids S q).length ≤
    (S.length*ids.length+1)*(ids.length+1)^q := by
  rw [largeList,grid_length]
  apply Nat.mul_le_mul
  · simpa only [List.length_map] using floors_length S (ids.map X.height)
  · rw [eligible,List.length_map]
    exact Nat.pow_le_pow_left (Nat.succ_le_succ (List.length_filter_le _ _)) _

variable {X d q} {b : Finset ι} {y : ι → ℝ} {r : ℚ}

theorem compact (all : ∀ i, i ∈ ids) (hy : X.Fits b y)
    (hd : 0 < d) (hq : X.capacity ≤ q*d) (hb : ∀ i ∈ b, d ≤ X.height i) :
    ∃ z : ι → ℚ, X.Fits b (fun i => (z i : ℝ)) ∧
      (∀ j ∈ b, z j ∈ largeList X d ids S q ∧ (z j:ℝ) ≤ y j) ∧
      ∀ i, ∀ a ∈ S, 0 ≤ a → ∀ j ∈ b, (a:ℝ)+X.height i ≤ y j → a+X.height i ≤ z j := by
  have hn : ∀ a ∈ floors S (ids.map X.height), 0 ≤ a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact le_rfl
    · exact of_decide_eq_true (List.mem_filter.mp ha).2
  have hh : ∀ a ∈ eligible X d ids, d ≤ a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hm (i) (hi : i ∈ b) : X.height i ∈ eligible X d ids :=
    List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨all i,decide_eq_true (hb i hi)⟩,rfl⟩
  obtain ⟨z,hz,h,_⟩ := compress hy List.mem_cons_self hn hd hh hq hm
  refine ⟨z,hz,fun j hj => ⟨(h j hj).1,(h j hj).2.1⟩,?_⟩
  intro i a ha hn j hj he
  apply (h j hj).2.2
  · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨a,ha,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,all i,rfl⟩,rfl⟩⟩,
      decide_eq_true (add_nonneg hn (X.pos i).le)⟩)
  · rwa [Rat.cast_add]

theorem inward {s : Finset ι} (hy : X.Fits s y) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hm : X.Meet i j) (hs : y i+X.height i ≤ r) (ht : r < X.height j) :
    y i+X.height i ≤ y j := by
  have hh : (r:ℝ) < X.height j := Rat.cast_lt.mpr ht
  have ne : i ≠ j := by rintro rfl; linarith [hy.bottom i hi]
  exact (hy.sep i hi j hj ne hm).resolve_right (by
    linarith [hy.bottom j hj,X.height_pos i])

end SAP.Contact
