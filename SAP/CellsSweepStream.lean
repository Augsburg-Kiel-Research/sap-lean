/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepTag

@[expose] public section

/-! The full stream of comparison frames has one record per explicit name. Its two sides use the same cuts. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

structure Witnesses (T : Schedule X m) (L : Scene ι) (R : ℚ) (w : ι → ℕ) : Prop where
  tall : ∀ A ∈ L.H, Here T A (w A) ∧ L.slack T R (w A) = L.v A
  floor : ∀ j ∈ L.F, Here T j (w j) ∧ L.slack T R (w j) = L.u j ∧
    ∃ A, L.Paired T (w j) A j ∧ r X A - X.height j = L.u j

theorem Physical.witnesses (T : Schedule X m) (h : L.Physical X R) :
    ∃ w, L.Witnesses T R w := by
  have hh (i : ι) : ∃ t,
      (i ∈ L.H → Here T i t ∧ L.slack T R t = L.v i) ∧
      (i ∈ L.F → Here T i t ∧ L.slack T R t = L.u i ∧
        ∃ A, L.Paired T t A i ∧ r X A - X.height i = L.u i) := by
    by_cases hi : i ∈ L.H
    · obtain ⟨t,ha,he⟩ := h.tall_witness T hi
      exact ⟨t.val,fun _ => ⟨ha.2,he⟩,fun hf => False.elim ((h.neighbors _ hf).1 hi)⟩
    by_cases hf : i ∈ L.F
    · obtain ⟨t,hj,he⟩ := h.floor_witness T hf
      exact ⟨t.val,fun ha => False.elim (hi ha),fun _ => ⟨hj.2,he⟩⟩
    exact ⟨0,fun ha => False.elim (hi ha),fun ha => False.elim (hf ha)⟩
  choose w hw using hh
  exact ⟨w,fun i => (hw i).1,fun j => (hw j).2⟩

instance (T : Schedule X m) (L : Scene ι) (R : ℚ) (j : ι) (t : ℕ) :
    Decidable (L.extended T R j t) := by unfold extended; infer_instance

variable [DecidableEq ι] (T L R) (w : ι → ℕ)

def meter (t : ℕ) : Option ℚ :=
  if (L.H.filter fun i => Here T i t).Nonempty then some (L.width T R t) else none

def prior (t : ℕ) : Option ℚ :=
  if t = 0 then none else L.meter T R (t-1)

def stream (t : ℕ) : Frame ι :=
  ⟨t,L.prior T R t,L.meter T R t,L.meter T R (t+1),L.slack T R t,
    (L.H.filter fun i => Here T i t).image fun i => L.tallTag i (w i),
    (L.F.filter fun j => L.extended T R j t).image fun j => L.crossing T R j (w j) t⟩

def fence (t : ℕ) : Fence ι :=
  ⟨L.prior T R t,L.meter T R t,
    (L.H.filter fun i => T.first i < t ∧ t ≤ T.last i).image fun i => L.tallTag i (w i),
    (L.F.filter fun j => L.firstSlot T R j < t ∧ t < L.afterSlot T R j).image
      fun j => Ongoing.mk (L.floorTag T R j (w j)) (Signal.scan (L.Qualifier T R j) m t)⟩

theorem stream_src (t : ℕ) : (L.stream T R w t).src T = L.fence T R w t := by
  rw [stream,fence,Frame.src]
  erw [Finset.filter_image,Finset.filter_image,Finset.image_image]
  simp only [tallTag,crossing,floorTag,
    Crossing.src,Function.comp_def,Here,extended]
  congr 2
  all_goals ext i; erw [mem_filter,mem_filter,mem_filter]; grind

theorem stream_dst (t : ℕ) : (L.stream T R w t).dst T = L.fence T R w (t+1) := by
  rw [stream,fence,Frame.dst]
  erw [Finset.filter_image,Finset.filter_image,Finset.image_image]
  simp only [tallTag,crossing,floorTag,
    Crossing.dst,Function.comp_def,Here,extended,prior,Nat.succ_ne_zero,
    ite_false,Nat.add_sub_cancel]
  congr 2
  all_goals ext i; erw [mem_filter,mem_filter,mem_filter]; grind

end Scene
end SAP.Quantitative.Saturation
