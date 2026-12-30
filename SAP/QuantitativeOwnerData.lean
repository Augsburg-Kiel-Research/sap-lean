/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerTime

@[expose] public section

/-!
The high-tall input after removal of the small-slack pairs.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

def κ : ℚ := 1/2^20
def ρ : ℚ := 1/2^25
def β : ℚ := 34/10000
def big : ℚ := 1/25

structure Data (ι : Type) [DecidableEq ι] where
  P : Classes ι
  y : ι → ℝ
  D : ι → Bool
  a : Bool
  hy : P.X.Fits P.s y
  hd : Position.Sides P y D
  hr : 2*P.r < P.X.capacity

namespace Data
variable {ι : Type} [DecidableEq ι] (Q : Data ι)

abbrev X := Q.P.X
abbrev H := (graph Q.P Q.y Q.D fineδ).H
abbrev J := (graph Q.P Q.y Q.D fineδ).J
abbrev floor := Saturation.J Q.P Q.y Q.D Q.a
abbrev side (a : Bool) := Joint.retained Q.P Q.y Q.D Joint.K a
def S := Q.side Q.a ∪ Q.side (!Q.a)
abbrev h (i : ι) := Q.X.height i
abbrev r (A : ι) := Q.P.residual A
abbrev s (i : ι) := limit Q.P Q.H i
abbrev b (i : ι) := inward Q.X Q.y (Q.D i) i
abbrev z (i : ι) := Q.b i + Q.h i
abbrev room (a : Bool) (A : ι) := clearance Q.X Q.y a A

def u (j : ι) := Q.s j - Q.h j
def major (A : ι) := A ∈ (graph Q.P Q.y Q.D fineδ).left Q.a
def Pair (A j : ι) := Q.X.Meet j A ∧ (1-κ)*Q.r A ≤ Q.h j

variable {Q} {i j A B : ι} {d : Bool}

theorem propsH (hA : A ∈ Q.H) : A ∈ Q.P.H ∧ A ∈ Q.P.s ∧ 0 < Q.r A ∧ Q.r A ≤ Q.P.r := by
  obtain ⟨_,_,ha,_⟩ := (graph Q.P Q.y Q.D fineδ).left_end hA
  obtain ⟨ht,hp,_⟩ := mem_left ha
  exact ⟨ht,(Classes.mem_tall ht).1,Rat.cast_pos.mp hp,(Classes.mem_tall ht).2⟩

theorem unique (hA : A ∈ Q.H) (hB : B ∈ Q.H) (hm : Q.X.Meet A B) : A = B :=
  by_contra fun he => Classes.tall_separated Q.hy Q.hr (propsH hA).1 (propsH hB).1 he hm

theorem opposite (hA : A ∈ Q.H) (h : Q.major A) :
    Q.room (!Q.a) A ≤ 1/2^600*(Q.r A:ℝ) :=
  (dominant ((graph Q.P Q.y Q.D fineδ).left_end hA).1 h).1.le

theorem minor (hA : A ∈ Q.H) (h : ¬Q.major A) :
    Q.room Q.a A < 1/2^600*(Q.r A:ℝ) := by
  obtain ⟨_,_,ha,_⟩ := (graph Q.P Q.y Q.D fineδ).left_end hA
  exact lt_of_not_ge fun he => h (mem_filter.mpr ⟨(mem_filter.mp ha).1,he⟩)

theorem partnerH (hA : A ∈ Q.H) :
    ∃ j ∈ Q.J, Q.X.Meet j A ∧ (1-1/2^39)*Q.r A ≤ Q.h j := by
  obtain ⟨_,_,ha,j,hj,hg,he⟩ := (graph Q.P Q.y Q.D fineδ).left_end hA
  refine ⟨j,hj,he.1,?_⟩
  have hh := (partner fine_precision hA ha hg he).2
  unfold fineδ at hh
  apply Rat.cast_le (K := ℝ) |>.mp
  push_cast
  exact hh

theorem propsJ (hj : j ∈ Q.J) : j ∈ Q.P.J ∧ j ∈ Q.P.near ∧ j ∈ Q.P.s := by
  have ht := (graph Q.P Q.y Q.D fineδ).subJ _ (covers _ _ _ _) hj
  have he := (mem_filter.mp ht).1
  exact ⟨ht,he,Position.sub_near _ he⟩

theorem side_dir (hi : i ∈ Q.side d) : Q.D i = d :=
  (Saturation.mem_T (mem_sdiff.mp hi).1).2.1

theorem side_in (hi : i ∈ Q.side d) : i ∈ Q.S := by
  rcases Bool.eq_or_eq_not d Q.a with hd|hd
  · exact mem_union_left _ (hd ▸ hi)
  · exact mem_union_right _ (hd ▸ hi)

theorem member (hi : i ∈ Q.S) : i ∈ Q.side (Q.D i) := by
  rcases mem_union.mp hi with hi|hi <;> rw [side_dir hi] <;> exact hi

theorem propsS (hi : i ∈ Q.S) :
    i ∈ Q.P.S ∧ i ∈ Q.P.near ∧ i ∈ Q.P.s ∧ (live Q.P Q.H i).Nonempty ∧
    (1-1/2^37)*(Q.s i:ℝ) ≤ Q.b i := by
  obtain ⟨h,_,_,hl,hb⟩ := Saturation.mem_T (mem_sdiff.mp (member hi)).1
  have he := (mem_filter.mp h).1
  exact ⟨h,he,Position.sub_near _ he,hl,hb⟩

theorem access (hi : i ∈ Q.P.near) (hA : A ∈ Q.H) (hm : Q.X.Meet i A) :
    Q.z i ≤ Q.room (Q.D i) A :=
  Q.hd.access i hi A (mem_filter.mpr ⟨(propsH hA).1,hm⟩)

theorem touched (hA : A ∈ Q.H) (hm : Q.X.Meet i A) : A ∈ live Q.P Q.H i :=
  mem_inter.mpr ⟨mem_filter.mpr ⟨(propsH hA).1,hm⟩,hA⟩

theorem s_upper (hA : A ∈ Q.H) (hm : Q.X.Meet i A) : Q.s i ≤ Q.r A :=
  Price.upper (touched hA hm)

theorem attainedS (hi : i ∈ Q.S) : ∃ A ∈ Q.H, Q.X.Meet i A ∧ Q.r A = Q.s i := by
  obtain ⟨A,hA,h⟩ := Price.attained (propsS hi).2.2.2.1
  exact ⟨A,(mem_inter.mp hA).2,(mem_filter.mp (mem_inter.mp hA).1).2,h⟩

theorem boundsS (hi : i ∈ Q.S) : 0 < Q.s i ∧ Q.s i ≤ Q.P.r ∧ Q.z i ≤ Q.s i := by
  obtain ⟨A,hA,_,e⟩ := attainedS hi
  have hx := propsH hA
  exact ⟨e ▸ hx.2.2.1,e ▸ hx.2.2.2,(Q.hd.range _ (propsS hi).2.1).trans
    (Rat.cast_le.mpr (Price.lower (propsS hi).2.2.2.1))⟩

end Data
end
end SAP.Quantitative.Owner
