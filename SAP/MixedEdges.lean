/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.EdgePartition

@[expose] public section

namespace SAP.Mixed
open Finset Contact Contact.Drawing Quantitative Quantitative.Cutoff
open Tiny (inward_fits)
variable {ι : Type} [LinearOrder ι]
    (X : Instance ι) (k : ℕ) (s : Finset ι) {y : ι → ℝ} {D : ι → Bool} (a : Bool)
    (hy : X.Fits s y) (hd : Position.Sides (classes X k s) y D)
include hy hd

theorem witnesses :
    Witnesses (classes X k s) (edgeLow X k s y D a) (edgeHigh X k s D a) := by
  let P := classes X k s
  have ht : 0 < σ := (Rat.cast_pos (K := ℝ)).mp (by rw [cast_σ]; exact sigma_pos)
  have ls := fun {i} (h : i ∈ edgeLow X k s y D a) => low_spec X k s y D a h
  have us := fun {i} (h : i ∈ edgeHigh X k s D a) => upper_spec X k s D a h
  refine ⟨fun _ h => (mem_filter.mp (ls h).1).1,fun _ h => (mem_filter.mp (us h).1).1,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨j,hj,hc⟩ := original (P := P) hy ht (mem_filter.mp h).1
      exact ⟨j,hj,fun _ hl => hc _ (ls hl).1⟩
    · obtain ⟨j,hj,hc⟩ := (exceptional_witness X k s hy hd h).2
      exact ⟨j,hj,fun _ hl act => (hc _ (ls hl).1 (ls hl).2 act).le⟩
  · intro i hi
    obtain ⟨j,hj,hc⟩ := original (P := P) hy ht (mem_filter.mp hi).1
    exact ⟨j,hj,fun _ h => hc _ ((mem_union.mp h).elim (fun h => (ls h).1) (fun h => (us h).1))⟩

theorem narrow_edges :
    Narrow X s (Tiny.inward X y a) (classes X k s).r σ (edgeLow X k s y D a) ∧
    Narrow X s (reflect X (Tiny.inward X y a)) (classes X k s).r σ (edgeHigh X k s D a) := by
  let P := classes X k s
  have ht : 0 < (σ : ℝ) := by rw [cast_σ]; exact sigma_pos
  have range (i) (hi : i ∈ P.near) : Tiny.inward X y (D i) i + X.height i ≤ P.r :=
    (hd.range i hi).trans (Rat.cast_le.mpr (Classes.room_bounds (P := P) hy hi).2)
  have short (i) (hi : i ∈ P.J) :
      (σ:ℝ)*(Tiny.inward X y (D i) i + X.height i) ≤ X.height i := by
    obtain ⟨hn,hb⟩ := mem_filter.mp hi
    have le : σ*P.room i ≤ X.height i := hb.le
    exact (mul_le_mul_of_nonneg_left (hd.range i hn) ht.le).trans (by exact_mod_cast le)
  have ls := fun {i} (h : i ∈ edgeLow X k s y D a) => low_spec X k s y D a h
  have us := fun {i} (h : i ∈ edgeHigh X k s D a) => upper_spec X k s D a h
  have eq : reflect X (Tiny.inward X y a) = Tiny.inward X y (!a) := by
    funext i
    cases a <;> simp [reflect,Tiny.inward]; ring
  rw [eq]
  refine ⟨⟨fun _ h => Position.sub_near P (ls h).1,?_,?_⟩,
    ⟨fun _ h => Position.sub_near P (us h).1,?_,?_⟩⟩
  · intro i hi
    rw [← (ls hi).2]
    exact range i (ls hi).1
  · intro i hi
    rcases mem_union.mp hi with h|h
    · rw [← (ls hi).2]
      exact short i (mem_filter.mp h).1
    · exact (exceptional_witness X k s hy hd h).1.le
  · intro i hi
    rw [← (us hi).2]
    exact range i (us hi).1
  · intro i hi
    rw [← (us hi).2]
    exact short i (mem_filter.mp hi).1

end SAP.Mixed
