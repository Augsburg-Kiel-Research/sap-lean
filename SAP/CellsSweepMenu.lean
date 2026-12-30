/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepTrials

@[expose] public section

/-! Polynomial lists of explicit labels. The rational positions and the two minima are reconstructed from integer codes and input slacks. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

structure Tall where
  main : ℚ
  band : ℚ
  v : ℚ
deriving DecidableEq

structure Floor where
  bottom : ℚ
  edge : ℚ
  u : ℚ
deriving DecidableEq

def tallCodes (s v : ℚ) : Finset Tall :=
  insert ⟨s / 2^96,s / 2^96,v⟩
    (((range (2^154+1)).image fun k => Tall.mk (s-step v k) s v) ∪
     ((range (2^250+1)).image fun k =>
       Tall.mk (Saturation.split s k) (Saturation.split s k) v))

def floorCodes (h u : ℚ) : Finset Floor :=
  (range (2^154+1)).image fun k => Floor.mk (step u k) ((1+1/2^146/2)*h) u

structure Menu (ι : Type) where
  tall : ι → Finset Tall
  floor : ι → Finset Floor
  κ : ℚ
  query : Bool

variable {ι : Type} (L : Scene ι) (M : Menu ι)

def tall (A : ι) : Tall := ⟨L.main A,L.band A,L.v A⟩
def floor (j : ι) : Floor := ⟨L.bottom j,L.edge j,L.u j⟩

structure Listed : Prop where
  type : L.κ = M.κ
  tests : L.query = M.query
  tall : ∀ A ∈ L.H, L.tall A ∈ M.tall A
  floor : ∀ j ∈ L.F, L.floor j ∈ M.floor j

variable [Fintype ι] (X : Instance ι) (R : ℚ)

def menu : Menu ι where
  tall A := (scalars X R).biUnion (tallCodes (r X A))
  floor j := (scalars X R).biUnion (floorCodes (X.height j))
  κ := 1/2^39
  query := true

def size (n : ℕ) := (1+n+n*n)*(1+((2^154+1)+(2^250+1)))

theorem scalars_card : (scalars X R).card ≤ 1 + Fintype.card ι + Fintype.card ι*Fintype.card ι := by
  apply (card_insert_le _ _).trans
  rw [Nat.add_comm, Nat.add_assoc 1]
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans_eq card_univ)
    (card_image_le.trans_eq (by rw [card_product,card_univ]))

theorem union_size {α : Type} [DecidableEq α] (f : ℚ → Finset α)
    (h : ∀ z, (f z).card ≤ 1+((2^154+1)+(2^250+1))) :
    ((scalars X R).biUnion f).card ≤ size (Fintype.card ι) := by
  apply card_biUnion_le.trans
  have hh := sum_le_card_nsmul (scalars X R) (fun u => (f u).card) _ (fun u _ => h u)
  rw [smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (scalars_card X R))

theorem menu_size (i : ι) :
    ((menu X R).tall i).card ≤ size (Fintype.card ι) ∧
    ((menu X R).floor i).card ≤ size (Fintype.card ι) := by
  constructor
  · apply union_size
    intro z
    apply (card_insert_le _ _).trans
    rw [Nat.add_comm]
    apply Nat.add_le_add_left
    apply (card_union_le _ _).trans
    exact Nat.add_le_add (card_image_le.trans_eq (card_range _))
      (card_image_le.trans_eq (card_range _))
  apply union_size
  intro z
  exact card_image_le.trans ((card_range _).trans_le (by decide))

end Scene
end SAP.Quantitative.Saturation
