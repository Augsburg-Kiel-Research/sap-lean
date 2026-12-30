/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ThreeRows

@[expose] public section


/-! It suffices to rule out the event that every output has a low score.
This permits later comparisons to rely on the numerical consequences of
earlier ones without giving any of those consequences to the algorithm. -/
namespace SAP.Quantitative

variable {ι : Type} {X : Instance ι} {s : Finset ι} {l r : List (Answer ι)}

def Quiet (X : Instance ι) (s : Finset ι) (l : List (Answer ι)) :=
  ∀ t, Covers X s l t → t ≤ 2+b

theorem Quiet.sub (h : Quiet X s l) (hr : ∀ a ∈ r, a ∈ l) : Quiet X s r :=
  fun _ hc => h _ (Cutoff.extend X hc hr)

theorem Quiet.left (h : Quiet X s (l++r)) : Quiet X s l :=
  h.sub fun _ ha => List.mem_append_left _ ha

theorem Quiet.right (h : Quiet X s (l++r)) : Quiet X s r :=
  h.sub fun _ ha => List.mem_append_right _ ha

theorem Quiet.both (hl : Quiet X s l) (hr : Quiet X s r) : Quiet X s (l++r) := by
  rintro t ⟨a,ha,hv⟩
  rcases List.mem_append.mp ha with h|h
  · exact hl t ⟨a,h,hv⟩
  · exact hr t ⟨a,h,hv⟩

namespace Cutoff
open Finset
variable {outputs : ℕ → List (Answer ι)}

theorem improved
    (valid : ∀ k ∈ range trials, ∀ a ∈ outputs k, X.Valid a)
    (win : ∀ k ∈ range trials, ∀ s : Finset ι, ∀ y, X.Fits s y →
      0 < X.value s → Retained X k s → ¬ Quiet X s (outputs k)) :
    X.Approx (3/2 - 1/2^128) (choose X outputs).tasks (choose X outputs).addr := by
  refine ⟨choose_valid valid,?_⟩
  rintro s ⟨y,hy⟩
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_div,Rat.cast_one,Rat.cast_pow]
  simp only [Rat.cast_ofNat]
  change (X.value s : ℝ) ≤ ratio * _
  rcases (X.value_nonneg s).eq_or_lt with hz | ho
  · rw [← hz, Rat.cast_zero]
    exact mul_nonneg ratio_pos.le (Rat.cast_nonneg.mpr (X.value_nonneg _))
  obtain ⟨k,hk,t,_,ht,hp,classes,_⟩ := finite_cutoff X hy
  have htpos : 0 < X.value t := by
    apply (Rat.cast_pos (K := ℝ)).mp
    have hh := mul_pos (show 0 < 3-f by norm_num [f]) (Rat.cast_pos (K := ℝ) |>.mpr ho)
    linarith only [hh,hp]
  apply ratio_of_target (Rat.cast_nonneg.mpr ho.le)
  by_contra! h
  apply win k hk t y ht htpos classes
  rintro score ⟨a,ha,hv⟩
  have ha' : a ∈ (List.range trials).flatMap outputs :=
    List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (mem_range.mp hk),ha⟩
  have hv' : (X.value a.tasks : ℝ) ≤ (X.value (choose X outputs).tasks : ℝ) :=
    Rat.cast_le.mpr (X.le_best ha')
  exact ideal_score_le (Rat.cast_pos.mpr ho) hp
    (hv.trans (mul_le_mul_of_nonneg_left hv' (by norm_num))) h

end Cutoff
end SAP.Quantitative
