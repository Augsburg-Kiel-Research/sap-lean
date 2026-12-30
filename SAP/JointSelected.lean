/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointAssembly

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

open Contact (large Place Listing flip reflect candidates)
open Contact.Drawing (bot top height center)
open Dissection
variable {L : List (Place P.X)} {t : Finset (Place P.X)} {p q : Place P.X}

noncomputable def benchmark (P : Classes ι) (y : ι → ℝ) (D : ι → Bool) (U : Finset ι) :=
  P.X.value (large P) + P.X.value (graph P y D coarseδ).J + P.X.value U

theorem Visible.value (h : Visible R U d w) :
    benchmark P y D U = P.X.value (large P) + P.X.value (lower P y D a U)
      + P.X.value (edge P y D (!a)) := by
  have he : edge P y D a ∪ edge P y D (!a) = (graph P y D coarseδ).J := by
    ext i
    cases a <;> cases f : D i <;> simp [edge,f]
  have hv : P.X.value (edge P y D a) + P.X.value (edge P y D (!a)) =
      P.X.value (graph P y D coarseδ).J := by
    rw [← he]
    exact (sum_union ((split h).mono_left subset_union_left)).symm
  have hi : P.X.value (lower P y D a U) = P.X.value (edge P y D a) + P.X.value U :=
    sum_union (disjoint_left.mpr fun _ hl hu => Outer.not_joint (Pins.small (h.sub hu)) (explicit hl))
  rw [benchmark,← hv,hi]
  ring

theorem Visible.profit (h : Visible R U d w) (g : Outer.Geometry P y)
    (hl : l ⊆ lower P y D a U) (hu : u ⊆ edge P y D (!a)) :
    P.X.value (large P ∪ l ∪ u) = P.X.value (large P) + P.X.value l + P.X.value u := by
  have big := (Contact.large_spec g.large).2.1
  have dl : Disjoint (large P) l := disjoint_left.mpr fun i hi hj =>
    small_excludes (low_spec h (hl hj)).1 (big _ hi)
  have du : Disjoint (large P ∪ l) u := by
    apply disjoint_left.mpr
    intro i hi hj
    rcases mem_union.mp hi with hm|hm
    · exact small_excludes (upper_spec (hu hj)).1 (big i hm)
    · exact disjoint_left.mp (split h) (hl hm) (hu hj)
  rw [Instance.value,sum_union du,sum_union dl]
  rfl

theorem Visible.selected (h : Visible R U d w) (g : Outer.Geometry P y)
    (ids : List ι) (all : ∀ i, i ∈ ids) {m n : ℕ} (hd : 0 < P.d)
    (hn : P.X.capacity ≤ n * P.d) {γ : ℚ} (hg : 0 ≤ γ)
    (tl : Trim P.X (lower P y D a U) (inward P.X y a) (anchors B (ids.map P.X.height)) γ m)
    (tu : Trim P.X (edge P y D (!a)) (reflect P.X (inward P.X y a))
      (anchors B (ids.map P.X.height)) γ m) :
    ∃ t, Drawing R U d w t (list P.X ids B P.d m n) ∧
      (1-γ)*benchmark P y D U ≤ t.sum (Contact.data P.X).weight := by
  obtain ⟨l,hl,bl,vl⟩ := tl
  obtain ⟨u,hu,bu,vu⟩ := tu
  obtain ⟨ans,F,ha⟩ := h.assemble g ids all hd hn hl hu bl bu
  obtain ⟨t,tv,he⟩ := F.lift ha all
  refine ⟨t,tv,?_⟩
  rw [he,ha.tasks,h.profit g hl hu,h.value]
  linarith only [vl,vu,mul_nonneg hg (P.X.value_nonneg (large P))]

end SAP.Joint
