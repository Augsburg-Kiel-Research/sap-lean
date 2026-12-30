/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsGoal

@[expose] public section

/-! The data transmitted by an explicit sweep, with lifetime tests using only the input and rational labels. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny


structure Scene (ι : Type) where
  a : Bool
  H : Finset ι
  F : Finset ι
  main : ι → ℚ
  band : ι → ℚ
  bottom : ι → ℚ
  edge : ι → ℚ
  v : ι → ℚ
  u : ι → ℚ
  κ : ℚ
  query : Bool

namespace Scene
variable {ι : Type} (L : Scene ι) (X : Instance ι)

def r (A : ι) := X.capacity - X.height A
def cover (A : ι) := r X A - L.main A
def space (d : Bool) (A : ι) := if d = L.a then L.main A else L.cover X A
def Pair (A j : ι) := X.Meet j A ∧ (1-L.κ)*r X A ≤ X.height j

def Meets (i : ι) := ∃ A ∈ L.H, X.Meet i A
def Low (i : ι) (p : ι → Prop) (q : ι → ι → Prop) :=
  ∃ A ∈ L.H, X.Meet i A ∧ (p A ∨ ∃ j ∈ L.F, X.Meet i j ∧ L.Pair X A j ∧ q A j)
def Finds (i : ι) (x : ℚ) :=
  Low L X i (fun A => r X A < x) (fun A j => r X A - X.height j < x)
def Qualifies (i j : ι) :=
  Low L X i (fun A => (1-1/2^146)*L.band A ≤ X.height j)
    (fun A k => (1-1/2^146)*(r X A - X.height k) ≤ X.height j)
def Joint (i : ι) (x : ℚ) :=
  (∃ A ∈ L.H, X.Meet i A ∧ L.v A < x) ∧
  (∃ j ∈ L.F, X.Meet i j ∧ L.u j < x ∧ L.Qualifies X i j)
def Test (i : ι) (x : ℚ) := L.Finds X i x ∨ L.query ∧ L.Joint X i x

def level (a : ℕ) (g : ℤ) := pow2 (8*Tiny.first a g)
def Group (a : ℕ) (g : ℤ) (i : ι) :=
  L.Test X i (level a (g+1)) ∧ ¬L.Test X i (level a g)
def Free (i : ι) (p : Cell) :=
  (∀ A ∈ L.H, X.Meet i A → mesh.right p.2 ≤ L.space X p.1 A) ∧
  (p.1 = L.a → ∀ j ∈ L.F, X.Meet i j →
    mesh.right p.2 ≤ L.bottom j ∨ L.edge j ≤ mesh.left p.2)

variable [DecidableEq ι]
def Permit (a : ℕ) (g : ℤ) (i : ι) (p : Cell) :=
  i ∉ L.H ∧ i ∉ L.F ∧ L.Group X a g i ∧ L.Free X i p

instance pairDec (A j : ι) : Decidable (L.Pair X A j) := by unfold Pair; infer_instance

instance lowDec (i : ι) (p : ι → Prop) (q : ι → ι → Prop)
    [DecidablePred p] [∀ A, DecidablePred (q A)] : Decidable (L.Low X i p q) := by
  unfold Low; infer_instance

instance testDec (i : ι) (x : ℚ) : Decidable (L.Test X i x) := by
  unfold Test Finds Joint Qualifies; infer_instance

instance permitDec (a : ℕ) (g : ℤ) (i : ι) (p : Cell) : Decidable (L.Permit X a g i p) := by
  unfold Permit Group Free; infer_instance

omit [DecidableEq ι] in
theorem test_mono {i : ι} {x y : ℚ} (h : x ≤ y) (ht : L.Test X i x) : L.Test X i y := by
  rcases ht with ⟨A,hA,hm,hf⟩|⟨hq,⟨A,hA,hm,hv⟩,j,hj,hij,hu,he⟩
  · left
    refine ⟨A,hA,hm,?_⟩
    rcases hf with h'|⟨j,hj,hij,hp,h'⟩
    · exact .inl (h'.trans_le h)
    exact .inr ⟨j,hj,hij,hp,h'.trans_le h⟩
  · exact .inr ⟨hq,⟨A,hA,hm,hv.trans_le h⟩,j,hj,hij,hu.trans_le h,he⟩

omit [DecidableEq ι] in
theorem level_mono (a : ℕ) : Monotone (level a) :=
  fun _ _ h => Tiny.mono.monotone (mul_le_mul_of_nonneg_left (Tiny.first_mono a h) (by norm_num))

variable {L X} {i : ι} {a : ℕ} {g g' : ℤ} {p q : Cell}

omit [DecidableEq ι] in
theorem Group.unique (hg : L.Group X a g i) (hh : L.Group X a g' i) : g = g' := by
  rcases lt_trichotomy g g' with h|h|h
  · exact False.elim (hh.2 (L.test_mono X (level_mono a (show g+1 ≤ g' from h)) hg.1))
  · exact h
  · exact False.elim (hg.2 (L.test_mono X (level_mono a (show g'+1 ≤ g from h)) hh.1))

omit [DecidableEq ι] in
theorem Permit.meets (h : L.Permit X a g i p) : L.Meets X i := by
  rcases h.2.2.1.1 with ⟨A,hA,hm,_⟩|⟨_,⟨A,hA,hm,_⟩,_⟩ <;> exact ⟨A,hA,hm⟩

end Scene
end SAP.Quantitative.Saturation
