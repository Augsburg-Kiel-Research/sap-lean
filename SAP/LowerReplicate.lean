/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerBlocks

@[expose] public section

/-! # Replicating a list of tests

Each expanded occurrence corresponds bijectively to a copy and an original
occurrence. Arbitrary permutations of the test ranks are allowed. The
cardinality and reward identities below account for repeated points.
-/

namespace SAP.Lower
open Finset
variable {n₀ m₀ n m P : ℕ}

structure Tests (n₀ m₀ : ℕ) where
  point : Fin n₀ → ℕ
  rank : Fin n₀ → Fin m₀
  four : ∀ k, (univ.filter fun i => rank i = k).card = 4

namespace Tests

def opened (T : Tests n₀ m₀) (a : Finset ℕ) : Finset (Fin n₀) :=
  univ.filter fun i => T.point i ∈ a

def Yes (T : Tests n₀ m₀) (ξ : ℚ) : Prop :=
  ∃ a : Finset ℕ, ((T.opened a).card : ℚ) = t*n₀ ∧
    (t-ξ)*n₀ ≤ (reward T.rank (T.opened a) : ℚ)

/-- The No inequality for a uniform distribution on D answers. -/
def No (T : Tests n₀ m₀) (ξ : ℚ) (D : ℕ) : Prop :=
  ∀ a : Fin D → Finset ℕ,
    (↑(∑ k, reward T.rank (T.opened (a k))) : ℚ) ≤ (D*n₀ : ℚ)*f+
      slope*max ((↑(∑ k, (T.opened (a k)).card) : ℚ)-t*(D*n₀)) 0+(D*n₀ : ℚ)*ξ

theorem size (T : Tests n₀ m₀) : n₀ = 4*m₀ := by
  have he := card_eq_sum_card_fiberwise
    (show Set.MapsTo T.rank (↑(univ : Finset (Fin n₀)) : Set _)
      (↑(univ : Finset (Fin m₀)) : Set _) from fun _ _ => mem_univ _)
  simpa [T.four,Nat.mul_comm] using he

end Tests

structure Copies (T : Tests n₀ m₀) (G : Gadget n m P) where
  index : ℕ → Fin G.D × Fin n₀
  bij : Set.BijOn index (↑(Icc 1 n) : Set ℕ) Set.univ
  tag : (Fin G.D × Fin m₀) ↪ Fin (n+1)
  ranks : ∀ i ∈ Icc 1 n, G.cellRank i = tag ((index i).1,T.rank (index i).2)
  points : Consecutive (fun i => T.point (index i).2) id
  batches : Consecutive (fun i => ((index i).1,T.point (index i).2)) id

namespace Copies

variable {T : Tests n₀ m₀} {G : Gadget n m P} (C : Copies T G)

def batch (i : ℕ) := ((C.index i).1,T.point (C.index i).2)

def cells (a : Fin G.D → Finset ℕ) :=
  (Icc 1 n).filter fun i => T.point (C.index i).2 ∈ a (C.index i).1

theorem batch_size (w : Fin G.D × ℕ) : ((Icc 1 n).filter fun i => C.batch i = w).card ≤ n₀ := by
  refine le_trans (card_le_card_of_injOn (t := (univ : Finset (Fin n₀)))
    (fun i => (C.index i).2) (fun _ _ => mem_univ _) ?_) (by simp)
  intro x hx y hy he
  obtain ⟨hl,ha⟩ := mem_filter.mp hx
  obtain ⟨hr,hb⟩ := mem_filter.mp hy
  exact C.bij.injOn hl hr (Prod.ext (congrArg (fun z : Fin G.D × ℕ => z.1) (ha.trans hb.symm)) he)

theorem slice (a : Fin G.D → Finset ℕ) (k : Fin G.D) (s : Finset (Fin n₀)) :
    ((C.cells a).filter fun i => (C.index i).1 = k ∧ (C.index i).2 ∈ s).card =
      ((T.opened (a k)).filter fun i => i ∈ s).card := by
  refine card_bij (fun i _ => (C.index i).2) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hs,hk,hm⟩ := mem_filter.mp hi
    have hu := (mem_filter.mp hs).2
    rw [hk] at hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,hm⟩
  · intro i hi j hj he
    obtain ⟨hs,hk,_⟩ := mem_filter.mp hi
    obtain ⟨hs',hk',_⟩ := mem_filter.mp hj
    exact C.bij.injOn (mem_filter.mp hs).1 (mem_filter.mp hs').1
      (Prod.ext (hk.trans hk'.symm) he)
  · intro j hj
    obtain ⟨i,hi,he⟩ := C.bij.surjOn (Set.mem_univ (k,j))
    obtain ⟨hs,hm⟩ := mem_filter.mp hj
    have hu := (mem_filter.mp hs).2
    refine ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,?_⟩,?_⟩ <;> simp [he,hu,hm]

theorem cells_count (a : Fin G.D → Finset ℕ) :
    (C.cells a).card = ∑ k, (T.opened (a k)).card := by
  rw [card_eq_sum_card_fiberwise
    (show Set.MapsTo (fun i => (C.index i).1) (↑(C.cells a) : Set ℕ)
      (↑(univ : Finset (Fin G.D)) : Set _) from fun _ _ => mem_univ _)]
  exact sum_congr rfl fun k _ => by simpa using C.slice a k univ

theorem rank_count (a : Fin G.D → Finset ℕ) (k : Fin G.D) (j : Fin m₀) :
    ((C.cells a).filter fun i => G.cellRank i = C.tag (k,j)).card =
    ((T.opened (a k)).filter fun i => T.rank i = j).card := by
  have he := C.slice a k (univ.filter fun i => T.rank i = j)
  simp only [mem_filter,mem_univ,true_and] at he
  rw [← he]
  congr 1
  apply filter_congr
  intro i hi
  rw [C.ranks i (mem_filter.mp hi).1]
  simp

theorem reward_sum (a : Fin G.D → Finset ℕ) :
    reward G.cellRank (C.cells a) = ∑ k, reward T.rank (T.opened (a k)) := by
  let w (j) := min 3 ((C.cells a).filter fun i => G.cellRank i = j).card
  have hz (j) (_ : j ∈ univ) (hj : j ∉ univ.image C.tag) : w j = 0 := by
    have he : ((C.cells a).filter fun i => G.cellRank i = j) = ∅ := by
      exact filter_false_of_mem fun i hi hu => hj (mem_image.mpr
        ⟨_,mem_univ _, (C.ranks i (mem_filter.mp hi).1).symm.trans hu⟩)
    simp [w,he]
  change univ.sum w = _
  rw [← sum_subset (subset_univ _) hz,sum_image C.tag.injective.injOn,Fintype.sum_prod_type]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => congrArg (min 3) (C.rank_count a k j)

theorem point_count (w : ℕ) :
    ((Icc 1 n).filter fun i => T.point (C.index i).2 = w).card =
      G.D*((univ.filter fun i => T.point i = w).card) := by
  have he := C.cells_count (fun _ => {w})
  simpa [cells,Tests.opened] using he

variable {ξ : ℚ}

theorem no_promise (h : Replication n₀ n G.D P ξ) (hno : T.No ξ G.D) :
    NoPromise (Icc 1 n) C.batch G.cellRank ξ := by
  intro a
  let answers (k : Fin G.D) := (a.filter fun w => w.1 = k).image Prod.snd
  have he : ((Icc 1 n).filter fun i => C.batch i ∈ a) = C.cells answers := by
    refine filter_congr fun i _ => ?_
    constructor
    · exact fun hi => mem_image.mpr ⟨C.batch i,mem_filter.mpr ⟨hi,rfl⟩,rfl⟩
    · intro hi
      obtain ⟨⟨k,w⟩,hm,hw⟩ := mem_image.mp hi
      obtain ⟨hs,hk⟩ := mem_filter.mp hm
      exact (show (k,w) = C.batch i from Prod.ext hk hw) ▸ hs
  have hn : ((Icc 1 n).card : ℚ) = G.D*n₀ := by
    have hh : (Icc 1 n).card = G.D*n₀ := by rw [Nat.card_Icc,Nat.mul_comm,← h.total]; omega
    exact_mod_cast hh
  dsimp only
  rw [he,hn,C.reward_sum,C.cells_count]
  exact hno answers

include C in
theorem yes_runs (h : Replication n₀ n G.D P ξ) (hy : T.Yes ξ) :
    ∃ R : G.Runs, (t-ξ)*n ≤ (reward G.cellRank R.opened : ℚ) := by
  obtain ⟨a,hs,hw⟩ := hy
  have hd (w) : G.D ∣ ((Icc 1 n).filter fun i => T.point (C.index i).2 = w).card := by
    rw [C.point_count]
    exact dvd_mul_right _ _
  have hn : (G.D : ℚ)*n₀ = n := by exact_mod_cast (Nat.mul_comm G.D n₀).trans h.total.symm
  have he : (↑(C.cells (fun _ => a)).card : ℚ) = t*n := by
    rw [C.cells_count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    rw [hs]
    linarith [congrArg (fun x : ℚ => t*x) hn]
  have hb : ((Icc 1 n).filter fun i => T.point (C.index i).2 ∉ a).card = P*G.D := by
    have hl := card_filter_add_card_filter_not (s := Icc 1 n)
      (fun i => T.point (C.index i).2 ∈ a)
    rw [show (Icc 1 n).card = n by rw [Nat.card_Icc];omega] at hl
    have hu := congrArg (fun x : ℕ => (x : ℚ)) hl
    rw [Nat.cast_add] at hu
    unfold cells at he
    have hp := G.pd
    unfold p at hp
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_mul]
    linarith
  obtain ⟨R,hr⟩ := G.block_answer C.points a hd hb
  refine ⟨R,?_⟩
  rw [hr]
  change _ ≤ (reward G.cellRank (C.cells (fun _ => a)) : ℚ)
  rw [C.reward_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hw (show (0 : ℚ) ≤ G.D by positivity),
    congrArg (fun x : ℚ => (t-ξ)*x) hn]

end Copies
end SAP.Lower
