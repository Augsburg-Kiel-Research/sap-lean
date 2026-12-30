/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerPhysical

@[expose] public section

/-!
Finite rational menus for both recovery sweeps. Each new coordinate is determined by one or two old residuals or pair slacks.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation.Scene (scalars)
variable {ι : Type} [DecidableEq ι] [Fintype ι] (X : Instance ι) (R d : ℚ)

def targets := scalars X R ∪ (scalars X R).image (24 * ·)

def lifts := (targets X R).image (fun x => 92/100*x)

def menu : Saturation.Scene.Menu ι where
  tall A := (scalars X R).biUnion fun v =>
    let s := Saturation.Scene.r X A
    insert ⟨d*s,s,v⟩ ((insert (lid d s v) (lifts X R)).image
      fun x => Saturation.Scene.Tall.mk (s-x) s v)
  floor j := (scalars X R).biUnion fun u =>
    (insert (d*u) (lifts X R)).image
      fun x => Saturation.Scene.Floor.mk x ((1+1/2^38)*X.height j) u
  κ := κ
  query := false

omit [DecidableEq ι] in
theorem lifts_count :
    (lifts X R).card ≤ 2*(1 + Fintype.card ι + Fintype.card ι*Fintype.card ι) := by
  rw [two_mul]
  exact card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add (Saturation.Scene.scalars_card X R)
      (card_image_le.trans (Saturation.Scene.scalars_card X R))))

omit [DecidableEq ι] in
theorem menu_size (i : ι) :
    let n := 1 + Fintype.card ι + Fintype.card ι*Fintype.card ι
    ((menu X R d).tall i).card ≤ n*(2*n+2) ∧ ((menu X R d).floor i).card ≤ n*(2*n+2) := by
  intro n
  have aux {α : Type} [DecidableEq α] (f : ℚ → Finset α)
      (h : ∀ z, (f z).card ≤ 2*n+2) : ((scalars X R).biUnion f).card ≤ n*(2*n+2) := by
    refine card_biUnion_le.trans ?_
    have hh := sum_le_card_nsmul (scalars X R) (fun u => (f u).card) _ (fun u _ => h u)
    rw [smul_eq_mul] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (Saturation.Scene.scalars_card X R))
  constructor
  · apply aux
    intro z
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right (card_image_le.trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (lifts_count X R) 1))) 1
  · apply aux
    intro z
    exact card_image_le.trans ((card_insert_le _ _).trans
      (Nat.add_le_add (lifts_count X R) (by decide)))

variable {Q : Data ι} {c : Paint} {F : Finset ι} {i j A : ι}

theorem residual_mem (Q : Data ι) (R : ℚ) (A : ι) : Q.r A ∈ scalars Q.X R :=
  mem_insert_of_mem (mem_union_left _
    (mem_image_of_mem (Saturation.Scene.r Q.X) (mem_univ A)))

theorem slack_mem (Q : Data ι) (R : ℚ) (A j : ι) : Q.r A - Q.h j ∈ scalars Q.X R :=
  mem_insert_of_mem (mem_union_right _ (mem_image.mpr
    ⟨(A,j),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩))

theorem M_mem (hi : i ∈ Q.S) : Q.M F i ∈ scalars Q.X R := by
  rcases Q.M_witness F i with e|⟨A,j,_,e⟩
  · obtain ⟨A,_,_,he⟩ := Data.attainedS hi
    rw [e,← he]
    exact residual_mem Q R A
  rw [← e]
  exact slack_mem Q R A j

theorem lift_mem (E : Event Q c) (hi : i ∈ Q.hard c) :
    92/100*E.target i ∈ lifts Q.X R := by
  have hh := (Data.hard_case hi).small
  apply mem_image_of_mem
  rcases min_choice (E.w i) (24*Q.M (Q.selected c) i) with h|h
  · rw [Event.target,h]
    exact mem_union_left _ (M_mem R hh)
  · rw [Event.target,h]
    exact mem_union_right _ (mem_image_of_mem _ (M_mem R hh))

end
end SAP.Quantitative.Owner
