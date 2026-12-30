/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TileAxes

@[expose] public section

namespace SAP.Contact.Drawing.Axes
open Finset
noncomputable section
open scoped Classical
variable {X Y : Finset ℝ} {P : Set Point} {b : Cell} {z : Point}

theorem finite_compl (S : Finset ℝ) : Dense (S : Set ℝ)ᶜ := by
  simpa [Set.sdiff_eq] using dense_univ.sdiff_finite S.finite_toSet

theorem Grid.reaches (g : Grid X Y P b) {V : Set Point}
    (hv : V = interior P ∨ V = Pᶜ) (h : z ∈ b.core) (hz : z ∈ closure V) :
    ∃ c ∈ cells X Y, z ∈ c.box ∧ c.core ⊆ V ∧ c.box ⊆ closure V := by
  have ho : IsOpen V := hv.elim (fun e => e.symm ▸ isOpen_interior)
    (fun e => e.symm ▸ g.closed.isOpen_compl)
  let A := (cells X Y).filter fun c => c.core ⊆ V ∧ c.box ⊆ closure V
  have dense := ((finite_compl X).prod (finite_compl Y)).open_subset_closure_inter
    (b.core_open.inter ho)
  have incl : b.core ∩ V ∩ ((X : Set ℝ)ᶜ ×ˢ (Y : Set ℝ)ᶜ) ⊆ ⋃ c ∈ A, c.box := by
    rintro p ⟨⟨hp,hm⟩,hx,hy⟩
    obtain ⟨c,hc,hp',hs⟩ := g.in_cell hp hx hy
    have sub : c.core ⊆ V := by
      rcases hv with rfl|rfl
      · exact hs.resolve_right (fun k => k hp' (interior_subset hm))
      · exact hs.resolve_left (fun k => hm (interior_subset (k hp')))
    have eq := Cell.closure_core hp'
    have keep : c ∈ A :=
      mem_filter.mpr ⟨hc,sub,eq ▸ closure_mono sub⟩
    exact Set.mem_iUnion₂.mpr ⟨c,keep,eq ▸ subset_closure hp'⟩
  have closed : IsClosed (⋃ c ∈ A, c.box) :=
    A.finite_toSet.isClosed_biUnion (fun _ _ => isClosed_Icc.prod isClosed_Icc)
  have cover := closure_minimal (dense.trans (closure_minimal incl closed)) closed
  obtain ⟨c,hc,hz'⟩ := Set.mem_iUnion₂.mp (cover (b.core_open.inter_closure ⟨h,hz⟩))
  exact ⟨c,(mem_filter.mp hc).1,hz',(mem_filter.mp hc).2⟩

def meet (a b : Cell) :=
  encode ((max a.l b.l,min a.r b.r),(max a.d b.d,min a.u b.u))

theorem overlap {a b : Cell} (ha : z ∈ a.box) (hb : z ∈ b.box)
    (h : Disjoint a.core b.core) :
    (meet a b).box = a.box ∩ b.box ∧ (meet a b).flat := by
  have x : max a.l b.l ≤ min a.r b.r :=
    (max_le ha.1.1 hb.1.1).trans (le_min ha.1.2 hb.1.2)
  have y : max a.d b.d ≤ min a.u b.u :=
    (max_le ha.2.1 hb.2.1).trans (le_min ha.2.2 hb.2.2)
  simp only [meet,encode,min_eq_left x,max_eq_right x,min_eq_left y,max_eq_right y,
    Cell.box,Cell.flat]
  constructor
  · ext p
    simp only [Set.mem_prod,Set.mem_inter_iff,Set.mem_Icc,max_le_iff,le_min_iff]
    tauto
  · by_contra! ne
    obtain ⟨u,hu,hu'⟩ := exists_between (x.lt_of_ne ne.1)
    obtain ⟨v,hv,hv'⟩ := exists_between (y.lt_of_ne ne.2)
    rw [max_lt_iff] at hu hv
    rw [lt_min_iff] at hu' hv'
    exact Set.disjoint_left.mp h
      (show (u,v) ∈ a.core from ⟨⟨hu.1,hu'.1⟩,hv.1,hv'.1⟩) ⟨⟨hu.2,hu'.2⟩,hv.2,hv'.2⟩

def edges (X Y : Finset ℝ) :=
  ((cells X Y) ×ˢ (cells X Y)).image fun p => meet p.1 p.2

theorem Grid.rim (g : Grid X Y P b) (h : z ∈ b.core) (hz : z ∈ frontier P)
    (reg : closure (interior P) = P) :
    ∃ c ∈ edges X Y, z ∈ c.box ∧ c.flat ∧ c.box ⊆ frontier P := by
  rw [frontier_eq_closure_inter_closure,g.closed.closure_eq] at hz
  have hi : z ∈ closure (interior P) := by rw [reg]; exact hz.1
  obtain ⟨a,ha,za,sa,ka⟩ := g.reaches (.inl rfl) h hi
  obtain ⟨d,hd,zd,sd,kd⟩ := g.reaches (.inr rfl) h hz.2
  obtain ⟨eq,hf⟩ := overlap za zd
    (Set.disjoint_left.mpr fun _ l r => sd r (interior_subset (sa l)))
  refine ⟨meet a d,mem_image.mpr ⟨(a,d),mem_product.mpr ⟨ha,hd⟩,rfl⟩,eq ▸ ?_,hf,?_⟩
  · exact ⟨za,zd⟩
  · rw [eq,frontier_eq_closure_inter_closure,g.closed.closure_eq]
    rw [reg] at ka
    exact Set.inter_subset_inter ka kd

end
end SAP.Contact.Drawing.Axes
