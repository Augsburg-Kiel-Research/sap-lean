/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepLists

@[expose] public section

/-! The frame catalogue depends only on input records and the explicit menus, with bounded subsets at any one time. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


namespace Job
variable (D : Job X m)

def identifiers := (univ : Finset ι).sort (· ≤ ·)

def tallList (i : ι) := tripleList (D.M.tall i) Tall.main Tall.band Tall.v Tall.mk
def floorList (i : ι) := tripleList (D.M.floor i) Floor.bottom Floor.edge Floor.u Floor.mk

def marks := (identifiers (ι := ι)).flatMap fun i =>
  (D.tallList i ×ˢ List.range m).map fun z => TallTag.mk i z.1 z.2

def bodies := (identifiers (ι := ι)).flatMap fun i =>
  (D.floorList i ×ˢ List.range m ×ˢ List.range m ×ˢ List.range (m+1) ×ˢ
    replies m ×ˢ replies m).map fun z =>
      FloorTag.mk i z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2

def actors := (D.bodies ×ˢ replies m ×ˢ replies m).map fun z =>
  Crossing.mk z.1 z.2.1 z.2.2

def meters := none :: ((rationals (scalars X D.R) ++
  (identifiers (ι := ι)).flatMap fun i => (D.tallList i).map Tall.band).map some)

def frameList (k : ℕ) :=
  (List.range m ×ˢ D.meters ×ˢ D.meters ×ˢ D.meters ×ˢ rationals (scalars X D.R) ×ˢ
    bags D.marks 1 ×ˢ bags D.actors k).map fun z =>
      Frame.mk z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2

theorem identifier (i : ι) : i ∈ identifiers (ι := ι) := (mem_sort _).mpr (mem_univ i)

end Job

namespace Sample
variable (h : Sample D.T D.R D.M L w)
include h

theorem mark_list {i : ι} (hi : i ∈ L.H) : L.tallTag i (w i) ∈ D.marks := by
  refine List.mem_flatMap.mpr ⟨i,Job.identifier _,List.mem_map.mpr ⟨(L.tall i,w i),
    List.mem_product.mpr ⟨triple_in (h.listed.tall i hi) rfl,?_⟩,rfl⟩⟩
  exact List.mem_range.mpr ((h.witnesses.tall _ hi).1.2.trans_lt (D.T.ends _))

theorem actor_list {j : ι} (hj : j ∈ L.F) (ht : t < m) :
    L.crossing D.T D.R j (w j) t ∈ D.actors := by
  let p := L.Qualifier D.T D.R j
  have hh : L.floorTag D.T D.R j (w j) ∈ D.bodies := by
    refine List.mem_flatMap.mpr ⟨j,Job.identifier _,List.mem_map.mpr
      ⟨(L.floor j,w j,L.firstSlot D.T D.R j,L.afterSlot D.T D.R j,Signal.near p m (D.T.first j),
        Signal.near p m (D.T.last j)),?_,rfl⟩⟩
    have hu := D.T.ends j
    have hf := (D.T.length j).trans_lt hu
    have hs := start_spec (Signal.correct p m (D.T.first j))
    have he := stop_spec (show D.T.last j + 1 ≤ m from hu) (Signal.correct p _ _)
    simp only [List.mem_product,List.mem_range]
    exact ⟨triple_in (h.listed.floor j hj) rfl,(h.witnesses.floor _ hj).1.2.trans_lt hu,
      hs.1.trans_lt hf,Nat.lt_succ_iff.mpr he.2.1,near_mem _ hf,near_mem _ hu⟩
  exact List.mem_map.mpr ⟨(L.floorTag D.T D.R j (w j),Signal.scan p m t,Signal.scan p m (t+1)),
    List.mem_product.mpr ⟨hh,List.mem_product.mpr ⟨scan_mem _ ht.le,scan_mem _ ht⟩⟩,rfl⟩

omit h [LinearOrder ι] in
theorem slack_list : L.slack D.T D.R t ∈ scalars X D.R := by
  rcases least_cases D.T L D.R t (r X) with he|⟨A,_,e⟩|⟨A,j,_,e⟩
  · rw [slack,he]; exact mem_insert_self _ _
  · rw [slack,←e]
    exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ A)))
  rw [slack,←e]
  exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
    ⟨(A,j),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩))

theorem meter_list (t : ℕ) : L.meter D.T D.R t ∈ D.meters := by
  rcases (L.H.filter fun i => Here D.T i t).eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [meter,he,ite_eq_right (Finset.not_nonempty_empty)]
    exact List.mem_cons_self
  have ha : L.TallAt D.T t i := mem_filter.mp hi
  rw [meter_eq h.physical h.hr ha]
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_append.mpr ?_,rfl⟩)
  rcases le_total (L.band i) (L.slack D.T D.R t) with hl|hu
  · rw [min_eq_left hl]
    exact .inr (List.mem_flatMap.mpr ⟨i,Job.identifier _,List.mem_map.mpr
      ⟨L.tall i,triple_in (h.listed.tall _ ha.1) rfl,rfl⟩⟩)
  rw [min_eq_right hu]
  exact .inl (rational_in (slack_list (D := D)))

theorem frame_list {k : ℕ} (ht : t < m)
    (hk : (L.projection D.T D.R w x t).floor.card ≤ k) :
    L.projection D.T D.R w x t ∈ D.frameList k := by
  let e := L.projection D.T D.R w x t
  refine List.mem_map.mpr ⟨(t,e.previous,e.reading,e.following,e.slack,e.tall,e.floor),?_,rfl⟩
  have hh : e.previous ∈ D.meters := by
    change L.prior D.T D.R t ∈ D.meters
    unfold prior
    split
    · exact List.mem_cons_self
    exact h.meter_list _
  simp only [List.mem_product]
  refine ⟨List.mem_range.mpr ht,hh,h.meter_list _,h.meter_list _,rational_in (slack_list (D := D)),
    bags_in (projection_tall_size h.physical.toFeasible) ?_,bags_in hk ?_⟩
  · intro d hd
    obtain ⟨i,ha,rfl⟩ := projection_tall.mp hd
    exact h.mark_list ha.1
  intro f hf
  obtain ⟨i,hi,_,_,rfl⟩ := projection_floor.mp hf
  exact h.actor_list hi ht

end Sample

end Scene
end SAP.Quantitative.Saturation
