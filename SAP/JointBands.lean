/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointAnchors
public import SAP.OuterScale

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

variable {R : Pins P y D a B} {U l u : Finset ι} {d : Bool} {w : ι → Bool}
    (h : Visible R U d w)

noncomputable def edge (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (a : Bool) :=
  (graph P y D coarseδ).J.filter fun i => D i = a

noncomputable def lower (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (a : Bool) (U : Finset ι) :=
  edge P y D a ∪ U

theorem explicit (hi : i ∈ edge P y D a) : i ∈ P.J :=
  (graph P y D coarseδ).subJ _ (covers _ _ _ _) (mem_filter.mp hi).1

theorem band (hy : P.X.Fits P.s y) (hd : Sides P y D) (hi : i ∈ edge P y D a) :
    (P.room i:ℝ) ≤ 101/100*P.X.height i ∧
    inward P.X y a i < (P.X.height i:ℝ)/4 ∧
    inward P.X y a i + P.X.height i ≤ P.r := by
  obtain ⟨hi',ha⟩ := mem_filter.mp hi
  obtain ⟨hn,_,hr,hb⟩ := bounds coarse_precision hy hd hi'
  have hl := (Rat.cast_le (K := ℝ) |>.mpr (Price.lower (partners coarse_precision hi').1)).trans hr
  have he : (Position.unit 3999:ℝ) ≤ 1/4 :=
    (Rat.cast_le.mpr (Position.unit_anti (by decide : 2 ≤ 3999))).trans (by norm_num [Position.unit])
  rw [← ha]
  have hs := (mem_filter.mp (explicit hi)).1
  exact ⟨hl,by linarith only [hb,mul_le_mul_of_nonneg_right he (P.X.height_pos i).le],
    (hd.range _ hs).trans (Rat.cast_le.mpr (Classes.room_bounds hy hs).2)⟩

structure Ready (P : Classes ι) (y : ι → ℝ) (s : Finset ι) (A : List ℚ) : Prop where
  sub : s ⊆ P.near
  bound : ∀ i ∈ s, y i+P.X.height i ≤ P.r
  anchor : Anchored P.X s y A

theorem upper_ready (hy : P.X.Fits P.s y) (hd : Sides P y D)
    (ids : List ι) (all : ∀ i, i ∈ ids) (a : Bool) (B : ℚ) :
    Ready P (inward P.X y a) (edge P y D a) (anchors B (ids.map P.X.height)) := by
  refine ⟨fun _ hi => (mem_filter.mp (explicit hi)).1,
    fun _ hi => (band hy hd hi).2.2,?_⟩
  intro i hi
  refine ⟨_,anchor_half (List.mem_map.mpr ⟨_,all i,rfl⟩),?_⟩
  have hn := (inward_fits hy a).bottom i (sub_near P (mem_filter.mp (explicit hi)).1)
  push_cast
  constructor <;> linarith only [hn,(band hy hd hi).2.1,P.X.height_pos i]

theorem Visible.ready (h : Visible R U d w) (ids : List ι) (all : ∀ i, i ∈ ids) :
    Ready P (inward P.X y a) (lower P y D a U) (anchors B (ids.map P.X.height)) ∧
    Ready P (Contact.reflect P.X (inward P.X y a)) (edge P y D (!a)) (anchors B (ids.map P.X.height)) := by
  have eq : Contact.reflect P.X (inward P.X y a) = inward P.X y (!a) := by
    funext i
    cases a <;> simp [Contact.reflect,Tiny.inward]; ring
  rw [eq]
  have hl := upper_ready R.fits R.sides ids all a B
  refine ⟨⟨union_subset hl.sub (fun _ hi => (mem_filter.mp (Pins.small (h.sub hi))).1),
    ?_,?_⟩,upper_ready R.fits R.sides ids all (!a) B⟩
  · intro i hi
    rcases mem_union.mp hi with e|e
    · exact hl.bound i e
    have ht := Pins.sub (h.sub e)
    have hn := (mem_filter.mp (mem_T ht).1).1
    rw [← (mem_T ht).2.1]
    exact (R.sides.range i hn).trans (Rat.cast_le.mpr (Classes.room_bounds R.fits hn).2)
  · intro i hi
    exact (mem_union.mp hi).elim (hl.anchor i) (fun e => R.anchor ids all (h.sub e))

end SAP.Joint
