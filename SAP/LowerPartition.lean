/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTimeline
public import SAP.LowerAggregate

@[expose] public section

/-! # Obtaining the gap partition certificate from a simultaneous placement -/

namespace SAP.Lower.Gadget
open Finset
variable {n m P : ℕ} (G : Gadget n m P)

def cellRank (i : ℕ) : Fin (n+1) := ⟨min (G.rank i) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

def jobRank (i : Fin m × Fin 3) : Fin (n+1) :=
  ⟨label i.1,by have := G.four; unfold label;omega⟩

theorem cell_eq {i : ℕ} (hi : i ∈ Icc 1 n) : (G.cellRank i).val = G.rank i :=
  min_eq_left ((G.last _ hi).trans (by have := G.four;omega))

namespace Positioned

variable {G : Gadget n m P} (A : Positioned G) (a : A.cuts)

theorem later {j : Job n m P} (hj : j ∈ A.localJobs a) : 2*a.val < start j ∨ a.val = 0 := by
  rcases A.mem_cuts.mp a.property with h|⟨i,hi,he⟩
  · exact Or.inr h
  left
  by_contra! h
  obtain ⟨hl,_,_⟩ := A.meets (mem_filter.mp hj).1
  have ht := hl.meet.1
  change ((2*n : ℕ) : ℚ) < ↑(G.stop j) at ht
  have ht' : 2*n < G.stop j := Nat.cast_lt.mp ht
  have hu := G.together A.upper hi.2.1 (by simp)
    (by simp only [start,stop];omega) (by simp only [start,stop];omega)
  have hc := G.together hi.2.1 hl.right
    (by intro h'; subst j; have := (A.elig a hj).2; contradiction)
    (by simp only [start];omega) (by unfold label at he; simp only [stop];omega)
  have hguard : (lowerGuard n i : ℝ) ≤ A.y j :=
    A.frame.starting_guard hl hu hc (G.guard_sizes i).1
  have hw : (floorAt n (A.nextCut a) : ℝ)+gapWidth n (A.cells a) = (lowerGuard n i : ℝ) := by
    have hu' := wall_distance (A.step a).1 (A.step a).2.1
    rw [← Rat.cast_add]
    change (↑(floorAt n (A.nextCut a)+gapWidth n (Icc (a.val+1) (A.nextCut a))) : ℝ) = _
    rw [← hu',← he]
    rfl
  have hp := (A.bounds a hj).2
  rw [hw] at hp
  have hd : (0 : ℝ) < G.height j := Rat.cast_pos.mpr (G.widths_positive j)
  linarith

theorem bars_g {i : ℕ} (hi : i ∈ A.gs a) : a.val+1 ≤ i := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  have h := A.later a (j := .g k) (mem_pick.mp hk)
  simp only [start] at h; unfold label;omega

theorem bars_h {i : ℕ} (hi : i ∈ A.hs a) : a.val+1 ≤ i := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  have h := A.later a (j := .h k) (mem_pick.mp hk)
  simp only [start] at h; unfold label;omega

noncomputable def gap : Gap (Fin m × Fin 3) n G.D (fun i => (G.cellRank i).val)
    (fun i => (G.jobRank i).val) where
  cells := A.cells a
  g := A.gs a
  h := A.hs a
  a := A.as_ a
  z := A.zs a
  first := a.val+1
  last := A.nextCut a
  j := A.early a
  l := A.late a
  inside _ := mem_Icc
  nonempty := A.cells_nonempty a
  bounded := (card_le_card (A.cells_subset a)).trans (by rw [Nat.card_Icc];omega)
  last_le := (A.step a).2.1
  guardG _ hi := A.bars_g a hi
  guardH _ hi := A.bars_h a hi
  ranks i _ := Nat.le_of_lt_succ (G.cellRank i).isLt
  slot₀ := (A.at_zero a).1
  slot₁ := A.at_one a
  slotR := (A.at_R a).1
  slotT := A.at_T a
  prior := A.at_prior a
  clock k := by
    have he : before (A.hs a) (fun i => (G.cellRank i).val) k = before (A.hs a) G.rank k := by
      unfold before
      congr 1
      exact filter_congr fun _ hi => by simp only [G.cell_eq (labels_le hi)]
    rw [he]
    exact A.at_clock a k
  width₀ := (A.at_zero a).2
  widthR := by
    have he : (A.as_ a).sum (replacement n (fun i => (G.cellRank i).val)) =
        (A.as_ a).sum (replacement n G.rank) := by
      apply sum_congr rfl
      intro i hi
      unfold replacement
      simp only [G.cell_eq (labels_le hi)]
    rw [he]
    exact (A.at_R a).2

theorem pick_bound {α : Type} [Fintype α] (j : α → Job n m P) (t : Finset α) :
    (∑ i, (t.filter fun x => j x ∈ A.localJobs i).card) ≤ t.card := by
  simp only [card_filter]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => 1) ?_).trans (by simp)
  intro x _
  rw [← card_filter]
  exact card_le_one.mpr fun _ hi _ hj =>
    (mem_filter.mp (mem_filter.mp hi).2).2.symm.trans (mem_filter.mp (mem_filter.mp hj).2).2

theorem reward_bound (k : Fin (n+1)) :
    (∑ i, ((A.gap i).z.filter fun x => G.jobRank x = k).card) ≤ 3 := by
  let t := univ.filter (fun x : Fin m × Fin 3 => G.jobRank x = k)
  have ht : t.card ≤ 3 := by
    refine le_trans (card_le_card_of_injOn (t := (univ : Finset (Fin 3))) Prod.snd
      (fun _ _ => mem_univ _) ?_) (by simp)
    intro x hx y hy he
    have hxy := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact Prod.ext (label_inj (congrArg Fin.val hxy)) he
  refine le_trans (le_of_eq ?_) ((A.pick_bound (fun x => .reward x.1 x.2) t).trans ht)
  apply sum_congr rfl
  intro i _
  change ((rewards (A.localJobs i)).filter fun x => G.jobRank x = k).card = _
  congr 1
  ext x
  simp [t,rewards,picks,and_comm]

noncomputable def partition : Partition A.cuts (Fin m × Fin 3) n G.D P G.cellRank G.jobRank where
  cells := Icc 1 n
  size := by rw [Nat.card_Icc];omega
  gap := A.gap
  cover := A.cover
  disjoint := A.cells_disjoint
  early := (A.pick_bound Job.early univ).trans (by simp)
  late := (A.pick_bound Job.late univ).trans (by simp)
  cap := A.reward_bound

end Positioned
end SAP.Lower.Gadget
