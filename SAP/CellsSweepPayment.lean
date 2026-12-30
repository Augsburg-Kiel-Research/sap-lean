/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepCertified

@[expose] public section

/-! An explicit label earns its profit at a single slot. The frame containing a payment retains the label at every valid resolution. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable {M : Menu ι} {d : TallTag ι} {e : Frame ι} {f z : Crossing ι}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ} {x : ℚ}

variable {q : ℕ → Frame ι} {s : ℕ} {v : FloorTag ι}

variable {c y : ℚ} {p b' : Fence ι}

variable {v' : ℕ} {b₁ b₂ : Answer ι}


def Frame.names (e : Frame ι) :=
  ((e.tall.filter fun d => d.witness = e.t).image TallTag.id) ∪
  ((e.floor.filter fun f => f.tag.witness = e.t).image fun f => f.tag.id)

def Frame.pay (X : Instance ι) (e : Frame ι) := X.value e.names

def paid (L : Scene ι) (w : ι → ℕ) (t : ℕ) := (L.H ∪ L.F).filter fun i => w i = t

def earnings (X : Instance ι) (L : Scene ι) (w : ι → ℕ) (l v : ℕ) :=
  ∑ t ∈ Ico l v, X.value (L.paid w t)

theorem projection_names (hw : L.Witnesses T R w)
    (hx : ∀ j ∈ L.F, w j = t → x ≤ X.height j) :
    (L.projection T R w x t).names = L.paid w t := by
  ext i
  constructor
  · intro hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      obtain ⟨A,hA,rfl⟩ := projection_tall.mp hd
      exact mem_filter.mpr ⟨mem_union_left _ hA.1,he⟩
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    obtain ⟨hf,he⟩ := mem_filter.mp hf
    obtain ⟨j,hj,_,_,rfl⟩ := projection_floor.mp hf
    exact mem_filter.mpr ⟨mem_union_right _ hj,he⟩
  intro hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rcases mem_union.mp hi with hi|hi
  · exact mem_union_left _ (mem_image.mpr ⟨_,mem_filter.mpr
      ⟨projection_tall.mpr ⟨i,⟨hi,he ▸ (hw.tall i hi).1⟩,rfl⟩,he⟩,rfl⟩)
  have ht := extended_here L R (hw.floor i hi).1
  rw [he] at ht
  exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr
    ⟨projection_floor.mpr ⟨i,hi,ht,hx _ hi he,rfl⟩,he⟩,rfl⟩)

theorem Sample.projection_pay (h : Sample T R M L w) (hs : level a g ≤ L.slack T R t)
    (hx : x ≤ cutoff a g) : (L.projection T R w x t).pay X = X.value (L.paid w t) := by
  rw [Frame.pay,projection_names h.witnesses]
  intro j hj he
  have hh := (h.witnesses.floor _ hj).2.1
  rw [he] at hh
  exact hx.trans (le_of_not_gt fun hl => (hs.trans_eq hh).not_gt (hidden_old h.physical hj hl))

theorem Sample.earnings_all (h : Sample T R M L w) :
    L.earnings X w 0 m = X.value L.H + X.value L.F := by
  rw [← h.physical.toFeasible.value]
  unfold earnings paid Instance.value
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hw : w i < m := by
    rcases mem_union.mp hi with hi|hi
    · exact (h.witnesses.tall _ hi).1.2.trans_lt (T.ends _)
    exact (h.witnesses.floor _ hi).1.2.trans_lt (T.ends _)
  simp [hw]

theorem earnings_split (hl : l ≤ s) (hu : s ≤ v') :
    L.earnings X w l v' = L.earnings X w l s + L.earnings X w s v' :=
  (sum_Ico_consecutive _ hl hu).symm

end Scene
end SAP.Quantitative.Saturation
