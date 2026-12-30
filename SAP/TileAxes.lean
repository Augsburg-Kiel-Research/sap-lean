/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Outline
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Separation.Basic

@[expose] public section

/-! A bound on the number of supporting lines gives a bound on the
number of rectangles needed to describe the entire region. -/
namespace SAP.Contact.Drawing
open Finset
noncomputable section
open scoped Classical

def Cell.core (c : Cell) : Set Point := Set.Ioo c.l c.r ×ˢ Set.Ioo c.d c.u

theorem Cell.core_open (c : Cell) : IsOpen c.core := isOpen_Ioo.prod isOpen_Ioo

theorem Cell.closure_core {c : Cell} {z : Point} (h : z ∈ c.core) : closure c.core = c.box := by
  rw [core,closure_prod_eq,closure_Ioo (h.1.1.trans h.1.2).ne,closure_Ioo (h.2.1.trans h.2.2).ne]
  rfl

namespace Axes
variable (X Y : Finset ℝ) (P : Set Point)

def avoids := ∀ p ∈ frontier P, p.1 ∈ X ∨ p.2 ∈ Y

def encode (z : (ℝ × ℝ) × (ℝ × ℝ)) : Cell :=
  ⟨min z.1.1 z.1.2,max z.1.1 z.1.2,min z.2.1 z.2.2,max z.2.1 z.2.2,
    min_le_max,min_le_max⟩

def cells := ((X ×ˢ X) ×ˢ (Y ×ˢ Y)).image encode

theorem size {n : ℕ} (hx : X.card ≤ n) (hy : Y.card ≤ n) :
    (cells X Y).card ≤ n^4 := by
  apply card_image_le.trans
  rw [card_product,card_product,card_product,show n^4 = n*n*(n*n) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul hx hx) (Nat.mul_le_mul hy hy)

theorem gap {l r x : ℝ} (hl : l ∈ X) (hr : r ∈ X) (hx : l < x ∧ x < r) :
    ∃ a ∈ X, ∃ b ∈ X, x ∈ Set.Ioo a b ∧ ∀ z ∈ Set.Ioo a b, z ∈ X → z = x := by
  let L := X.filter (· < x)
  let R := X.filter (x < ·)
  have he : L.Nonempty := ⟨l,mem_filter.mpr ⟨hl,hx.1⟩⟩
  have he' : R.Nonempty := ⟨r,mem_filter.mpr ⟨hr,hx.2⟩⟩
  obtain ⟨ha,u⟩ := mem_filter.mp (L.max'_mem he)
  obtain ⟨hb,v⟩ := mem_filter.mp (R.min'_mem he')
  refine ⟨L.max' he,ha,R.min' he',hb,⟨u,v⟩,fun z hz h => ?_⟩
  exact le_antisymm (le_of_not_gt fun p => hz.2.not_ge (min'_le _ _ (mem_filter.mpr ⟨h,p⟩)))
    (le_of_not_gt fun p => hz.1.not_ge (le_max' _ _ (mem_filter.mpr ⟨h,p⟩)))

variable {X Y P} {b : Cell} {z : Point}

/-- The fixed frame is enlarged before this lemma is applied. -/
structure Grid (X Y : Finset ℝ) (P : Set Point) (b : Cell) : Prop where
  closed : IsClosed P
  axes : avoids X Y P
  ends : b.l ∈ X ∧ b.r ∈ X ∧ b.d ∈ Y ∧ b.u ∈ Y

theorem Grid.in_cell (g : Grid X Y P b) (h : z ∈ b.core) (hx : z.1 ∉ X) (hy : z.2 ∉ Y) :
    ∃ c ∈ cells X Y, z ∈ c.core ∧ (c.core ⊆ interior P ∨ c.core ⊆ Pᶜ) := by
  obtain ⟨l,r,d,u⟩ := g.ends
  obtain ⟨a,ha,a',ha',hz,ax⟩ := gap X l r h.1
  obtain ⟨v,hv,v',hv',hz',ay⟩ := gap Y d u h.2
  let c : Cell := ⟨a,a',v,v',(hz.1.trans hz.2).le,(hz'.1.trans hz'.2).le⟩
  have hc : c ∈ cells X Y := by
    refine mem_image.mpr ⟨((a,a'),(v,v')),
      mem_product.mpr ⟨mem_product.mpr ⟨ha,ha'⟩,mem_product.mpr ⟨hv,hv'⟩⟩,?_⟩
    simp only [encode,c,min_eq_left (hz.1.trans hz.2).le,max_eq_right (hz.1.trans hz.2).le,
      min_eq_left (hz'.1.trans hz'.2).le,max_eq_right (hz'.1.trans hz'.2).le]
  refine ⟨c,hc,⟨hz,hz'⟩,?_⟩
  have cover : c.core ⊆ interior P ∪ Pᶜ := by
    intro w hw
    by_cases hw' : w ∈ P
    · left
      by_contra hn
      rcases g.axes w ⟨subset_closure hw',hn⟩ with h|h
      · exact hx (ax w.1 hw.1 h ▸ h)
      · exact hy (ay w.2 hw.2 h ▸ h)
    · exact .inr hw'
  exact IsPreconnected.subset_or_subset isOpen_interior g.closed.isOpen_compl
    (Set.disjoint_left.mpr fun _ a b => b (interior_subset a)) cover
    (isPreconnected_Ioo.prod isPreconnected_Ioo)

end Axes
end
end SAP.Contact.Drawing
