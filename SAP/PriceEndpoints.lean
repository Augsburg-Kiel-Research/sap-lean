/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceNetwork

@[expose] public section

namespace SAP.Quantitative.Price.Network
open Finset Cutoff Tiny.Layer
open scoped Classical
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {G : Network ι} {d : ℝ}

theorem split_sub (G : Network ι) : G.split ⊆ G.left false ∪ G.left true :=
  inter_subset_left.trans subset_union_left

theorem single_price (c : G.Covers P) (h : G.Bound P d) {U : Finset ι}
    (hu : U ⊆ G.single) : wt P U ≤ wt P (G.goals U) + 2*d := by
  have eq : U = (U ∩ G.left false) ∪ (U ∩ G.left true) := by
    ext i
    simp only [mem_union,mem_inter]
    exact ⟨fun hi => (mem_union.mp (mem_sdiff.mp (hu hi)).1).imp
      (fun h => ⟨hi,h⟩) (fun h => ⟨hi,h⟩),fun h => h.elim And.left And.left⟩
  have dis : Disjoint (U ∩ G.left false) (U ∩ G.left true) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp (hu (mem_inter.mp hi).1)).2
      (mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_inter.mp hj).2⟩)
  have ds : Disjoint (G.reach U false) (G.reach U true) :=
    c.apart.mono (filter_subset _ _) (filter_subset _ _)
  have v (a : Bool) : wt P (U ∩ G.left a) ≤ wt P (G.reach U a) + d :=
    h a _ inter_subset_right
  unfold goals
  rw [Price.union P ds,show wt P U = _ from (congrArg (wt P) eq).trans (Price.union P dis)]
  linarith only [v false,v true]

theorem dead (G : Network ι) : G.goals (G.single \ G.H) = ∅ := by
  have none (a : Bool) : G.reach (G.single \ G.H) a = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
    obtain ⟨hl,i,hi,h⟩ := mem_filter.mp hj
    obtain ⟨h0,ha⟩ := mem_inter.mp hi
    obtain ⟨hs,hn⟩ := mem_sdiff.mp h0
    exact hn (mem_filter.mpr ⟨hs,a,ha,j,hl,h⟩)
  simp [goals,none]

theorem endpoint_bound (c : G.Covers P) (h : G.Bound P d) :
    wt P G.single - 2*d ≤ wt P G.H ∧ wt P G.single - 2*d ≤ wt P G.J := by
  have hl := single_price c h (sdiff_subset (s := G.single) (t := G.H))
  rw [dead,empty] at hl
  have hdiff : wt P (G.single \ G.H) + wt P G.H = wt P G.single :=
    Price.diff P (filter_subset _ _)
  exact ⟨by linarith only [hl,hdiff],sub_le_iff_le_add.mpr (single_price c h Subset.rfl)⟩

theorem single_mass (c : G.Covers P) : wt P G.single + wt P G.split + full P = wt P P.H := by
  have e : wt P G.single + wt P G.split = wt P (G.left false ∪ G.left true) :=
    Price.diff P G.split_sub
  rw [e,c.all]
  exact Price.diff P (filter_subset _ _)

theorem split_charge (hp : 0 < P.X.value P.s) (c : G.Covers P) (h : G.Bound P d)
    (hn : (P.mass hp).Near) (hf : full P ≤ 3*b) : wt P G.split ≤ 2*d+6*b := by
  have hh : wt P P.J ≤ wt P P.H + 3*b := hn.J_bounds.2
  have hr (a : Bool) : wt P (G.left a) ≤ wt P (G.right a) + d :=
    (h a _ Subset.rfl).trans (add_le_add_left (mono P hp (filter_subset _ _)) _)
  have hj := mono P hp (union_subset (c.sub false) (c.sub true))
  rw [Price.union P c.apart] at hj
  have e := inclusion P (G.left false) (G.left true)
  change _ + wt P G.split = _ at e
  have f := Price.diff P G.split_sub
  change wt P G.single + wt P G.split = _ at f
  linarith only [hh,hf,hr false,hr true,hj,e,f,single_mass c]

/-- Every retained task has a partner among the retained tasks.
No simultaneous matching of those partners will be needed. -/
theorem accounting (hp : 0 < P.X.value P.s) (c : G.Covers P) (h : G.Bound P d)
    (hn : (P.mass hp).Near) (hf : full P ≤ 3*b) :
    ∃ t : Flow (P.mass hp) (full P) d,
      t.missH = wt P (P.H \ G.H) ∧ t.missJ = wt P (P.J \ G.J) := by
  have e : wt P G.single + wt P G.split + full P = (P.mass hp).H := single_mass c
  obtain ⟨l,r⟩ := endpoint_bound c h
  have hl : wt P (P.H \ G.H) + wt P G.H = (P.mass hp).H := Price.diff P (G.subH P c)
  have hr : wt P (P.J \ G.J) + wt P G.J = (P.mass hp).J := Price.diff P (G.subJ P c)
  exact ⟨⟨wt P G.split,wt P G.single - 2*d,wt P (P.H \ G.H),wt P (P.J \ G.J),split_charge hp c h hn hf,
    by linarith only [e],by linarith only [hl,l],by linarith only [hr,r]⟩,rfl,rfl⟩

end SAP.Quantitative.Price.Network
