/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepPorts

@[expose] public section

/-! The finite region table is indexed by two cut times and their signatures. A higher option selects only a row already tabulated at the next rank. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


structure Region (ι : Type) where
  l : ℕ
  v : ℕ
  P : Fence ι
  B : Fence ι
deriving DecidableEq

structure Record (ι : Type) where
  key : Region ι
  flag : Bool
  saved : Parcel ι

def Region.src (J : Region ι) : Vertex ι := (J.P,J.l,false)
def Region.dst (J : Region ι) (flag : Bool) : Vertex ι := (J.B,J.v,flag)

def Region.reduce (X : Instance ι) (c : ℚ) (J : Region ι) : Region ι :=
  ⟨J.l,J.v,J.P.visible X c,J.B.visible X c⟩

def Job.regions (D : Job X m) (x : ℚ) : List (Region ι) :=
  (((List.range (m+1) ×ˢ List.range (m+1)).filter fun z => decide (z.1 < z.2)) ×ˢ
    D.boundary x ×ˢ D.boundary x).map fun z => ⟨z.1.1,z.1.2,z.2.1,z.2.2⟩

theorem Job.region_iff {J : Region ι} : J ∈ D.regions x ↔
    J.l < J.v ∧ J.v ≤ m ∧ J.P ∈ D.boundary x ∧ J.B ∈ D.boundary x := by
  constructor
  · intro ho
    obtain ⟨⟨⟨l,v⟩,P,B⟩,h,rfl⟩ := List.mem_map.mp ho
    simp only [List.mem_product,List.mem_filter,List.mem_range,decide_eq_true_eq] at h
    exact ⟨h.1.2,Nat.lt_succ_iff.mp h.1.1.2,h.2⟩
  rintro ⟨hl,hu,hp,hb⟩
  refine List.mem_map.mpr ⟨((J.l,J.v),J.P,J.B),?_,rfl⟩
  simp only [List.mem_product,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨⟨⟨by omega,by omega⟩,hl⟩,hp,hb⟩

theorem Job.region_project {J : Region ι} (h : J ∈ D.regions x) (hx : x ≤ c) :
    J.reduce X c ∈ D.regions c := by
  obtain ⟨hl,hu,hp,hb⟩ := region_iff.mp h
  exact region_iff.mpr ⟨hl,hu,D.boundary_project hx hp,D.boundary_project hx hb⟩

def TableOK (D : Job X m) (g : ℤ) (rs : List (Record ι)) :=
  ∀ r ∈ rs, GoodRow D (cutoff D.a g) (level D.a g) g r.key.src (r.key.dst r.flag) r.saved

def optionsFor (D : Job X m) (x y : ℚ) (g : ℤ) (rs : List (Record ι))
    (J : Region ι) : List (Step ι m) :=
  (if gapPass D x y J.l J.v J.P J.B then [gapStep D g J.l J.v J.P J.B] else []) ++
  (rs.filter fun r => decide (r.key = J.reduce X (cutoff D.a (g+1)) ∧
    passes D x g J.l J.v J.P J.B r.saved)).map fun r =>
      liftStep D g J.l J.v J.P J.B r.saved

def tiles (D : Job X m) (x y : ℚ) (g : ℤ) (rs : List (Record ι)) :=
  (([false,true] ×ˢ (D.frameList maxActors).filter fun e => decide (ready D x y g e)).map
    fun z => singleStep D g z.1 z.2) ++
  (D.regions x).flatMap (optionsFor D x y g rs)

variable {rs : List (Record ι)} {J : Region ι}

theorem tiles_ok (hp : Proper D.a g x y) (h : TableOK D (g+1) rs) :
    ∀ e ∈ tiles D x y g rs, StepOK D x y g e := by
  intro e he
  rcases List.mem_append.mp he with he|he
  · obtain ⟨⟨flag,f⟩,hf,rfl⟩ := List.mem_map.mp he
    exact single_ok (of_decide_eq_true (List.mem_filter.mp (List.mem_product.mp hf).2).2) hp
  obtain ⟨J,_,he⟩ := List.mem_flatMap.mp he
  unfold optionsFor at he
  rcases List.mem_append.mp he with he|he
  · split at he
    next hh =>
      obtain rfl := List.mem_singleton.mp he
      exact gap_step_ok hh
    contradiction
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  obtain ⟨hr,hh⟩ := List.mem_filter.mp hr
  obtain ⟨he,hp'⟩ := of_decide_eq_true hh
  have hh' := h _ hr
  rw [he] at hh'
  exact lift_ok hp hp' rfl rfl hh'

end Scene
end SAP.Quantitative.Saturation
