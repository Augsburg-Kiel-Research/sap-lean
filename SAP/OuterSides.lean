/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterPick

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
open Quantitative.Cutoff (shortCutoff)
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {l u : Finset ι}
    {far col : Bool} {i j : ι}

open Quantitative.Cutoff (shortNames)
open Quantitative.Saturation (prelim)
open Position (Sides extraNames)
open scoped Classical
variable {D : ι → Bool} {a : Bool} {r : Finset ι}

variable (h : Pick P y D a far col r)
include h

theorem Pick.chosen :
    Chosen P (Tiny.inward P.X y a) (lo P y D a ∪ r) (up P y D a) far col := by
  have hh {i} (hi : i ∈ lo P y D a ∪ r) (hs : i ∈ P.S) : i ∈ r :=
    (mem_union.mp hi).resolve_left fun e => not_joint hs (kept_spec (mem_filter.mp e).1).1
  refine ⟨union_subset_union (fun _ hi => (kept_spec (mem_filter.mp hi).1).1)
    (fun _ hi => h.small hi),fun _ hi => (kept_spec (mem_filter.mp hi).1).1,?_,?_,
    fun i hi hs => h.bounded (hh hi hs),
    fun i hi hs => ⟨h.direct i (hh hi hs),h.color i (hh hi hs)⟩⟩
  · intro i hi hj
    rcases mem_union.mp hi with hl|hu
    · have h' := (mem_union.mp hl).resolve_right (fun hr => not_joint (h.small hr) hj)
      exact (kept_spec (mem_filter.mp h').1).2.1
    · exact (kept_spec (mem_filter.mp hu).1).2.1
  · intro i hi hj
    have h' := (mem_union.mp hi).resolve_right (fun hr => not_joint (h.small hr) hj)
    exact ((kept_spec (mem_filter.mp h').1).2.2 (mem_filter.mp h').2).le

theorem Pick.lower_side (hi : i ∈ lo P y D a ∪ r) : D i = a :=
  (mem_union.mp hi).elim (fun hl => (mem_filter.mp hl).2) (fun hr => h.side i hr)

theorem Pick.bands (g : Geometry P y) (hd : Sides P y D) :
    Narrow P.X P.s (Tiny.inward P.X y a) P.r P.τ (lo P y D a ∪ r) ∧
    Narrow P.X P.s (reflect P.X (Tiny.inward P.X y a)) P.r P.τ (up P y D a) := by
  have ht := Rat.cast_pos (K := ℝ) |>.mpr g.pos
  have range (i) (hi : i ∈ P.near) : Tiny.inward P.X y (D i) i + P.X.height i ≤ P.r :=
    (hd.range i hi).trans (Rat.cast_le.mpr (Classes.room_bounds g.fits hi).2)
  have short (i) (hi : i ∈ P.J) :
      (P.τ:ℝ)*(Tiny.inward P.X y (D i) i + P.X.height i) ≤ P.X.height i := by
    obtain ⟨hn,hb⟩ := mem_filter.mp hi
    exact (mul_le_mul_of_nonneg_left (hd.range i hn) ht.le).trans (by
      rw [← Rat.cast_mul]
      exact Rat.cast_le.mpr hb.le)
  have ls := fun {i} (hi : i ∈ lo P y D a ∪ r) => h.chosen.near (mem_union_left _ hi)
  have us := fun {i} (hi : i ∈ up P y D a) => h.chosen.near (mem_union_right _ hi)
  have ea {i} (hi : i ∈ up P y D a) : D i = !a := by
    have hh := (mem_filter.mp hi).2
    revert hh
    cases D i <;> cases a <;> simp
  have eq : reflect P.X (Tiny.inward P.X y a) = Tiny.inward P.X y (!a) := by
    funext i
    cases a <;> simp [reflect,Tiny.inward]; ring
  rw [eq]
  refine ⟨⟨fun _ hi => Position.sub_near P (ls hi),?_,?_⟩,
    ⟨fun _ hi => Position.sub_near P (us hi),?_,?_⟩⟩
  · intro i hi
    rw [← h.lower_side hi]
    exact range i (ls hi)
  · intro i hi
    rcases mem_union.mp hi with hl|hr
    · rw [← h.lower_side hi]
      exact short i (kept_spec (mem_filter.mp hl).1).1
    apply le_trans (mul_le_mul_of_nonneg_left (h.bounded hr) ht.le)
    rw [← mul_assoc]
    apply mul_le_of_le_one_left (P.X.height_pos i).le
    have h' := Rat.cast_le (K := ℝ) |>.mpr g.tight
    rwa [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] at h'
  · intro i hi
    rw [← ea hi]
    exact range i (us hi)
  · intro i hi
    rw [← ea hi]
    exact short i (h.chosen.upper hi)

end SAP.Outer
