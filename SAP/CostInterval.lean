/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPowers
public import SAP.CostResidue
public import SAP.RuntimeMenu

@[expose] public section

namespace SAP.Runtime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}

open Finset

def consecutive (l r : ℤ) := (List.range (r-l).toNat).map fun i : ℕ => l+(i:ℤ)

theorem consecutive_sorted (l r : ℤ) : (consecutive l r).SortedLT := by
  apply List.sortedLT_iff_pairwise.mpr
  rw [consecutive,List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro i j h
  change l+(i:ℤ) < l+(j:ℤ)
  omega

theorem consecutive_set (l r : ℤ) : (consecutive l r).toFinset = Ico l r := by
  ext i
  simp only [consecutive,List.mem_toFinset,List.mem_map,List.mem_range,mem_Ico]
  constructor
  · rintro ⟨k,hk,h⟩; omega
  · intro h
    exact ⟨(i-l).toNat,by omega,by omega⟩

namespace Runs
variable {a b : Ω → ℤ}

theorem scaleZ (h : Runs e a) {n : Ω → ℕ} (k : Runs e n) :
    Runs e (fun x => (n x:ℤ)*a x) := by
  apply ((k.times h.toNat).fromParts (k.times h.minusPart)).congr
  intro x
  rw [Int.natCast_mul,Int.natCast_mul,← mul_sub]
  exact congrArg _ (by omega)

theorem consecutiveZ (h : Runs e a) (k : Runs e b) :
    Runs e (fun x => consecutive (a x) (b x)) := by
  unfold consecutive
  apply (k.subZ h).toNat.range.select
  exact h.capture.addZ Runs.slot.intCast

theorem enumZ (h : Runs e a) (k : Runs e b) (p : Ω → ℤ → Prop) [∀ x, DecidablePred (p x)]
    (hp : Runs (read (fun x => consecutive (a x) (b x+1)) e (fun _ i => i))
      (fun v => decide (p v.w v.item))) :
    Runs e (fun x => ((Icc (a x) (b x)).filter (p x)).sort (· ≤ ·)) := by
  apply ((h.consecutiveZ (k.addZ (.const 1))).keep (fun x i => decide (p x i)) hp).congr
  intro x
  have he : ((consecutive (a x) (b x+1)).filter fun i => decide (p x i)).toFinset =
      (Icc (a x) (b x)).filter (p x) := by
    ext i
    have hh := Finset.ext_iff.mp (consecutive_set (a x) (b x+1)) i
    simp only [List.mem_toFinset,mem_Ico] at hh
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_filter,mem_Icc,hh]
    exact and_congr_left fun _ => and_congr_right fun _ => by omega
  rw [← he]
  symm
  apply List.SortedLT.sort_toFinset
  apply List.sortedLT_iff_pairwise.mpr
  exact (consecutive_sorted _ _).pairwise.filter _

end Runs
end SAP.Runtime
