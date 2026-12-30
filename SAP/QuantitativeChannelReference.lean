/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSurveyCrop

@[expose] public section

/-!
# Input-only scene guesses and the reference time path
-/
namespace SAP.Quantitative.Trim.Scene
open Finset Tile Rows Time
variable {ι : Type} [LinearOrder ι] [Fintype ι] (X : Instance ι) (all : Finset ι)

def points := (insert 0 (univ.image X.height)).sort (· ≤ ·)

def ids := (univ.sort (· ≤ ·) : List ι)

def firstEdges := none :: (edges X all).map some

def guesses := (states X all).flatMap fun l => (states X all).flatMap fun r =>
  (boundaries X).flatMap fun t =>
  (firstEdges X all).flatMap fun e => (firstEdges X all).flatMap fun f =>
  (ids (ι := ι)).flatMap fun j => (ids (ι := ι)).flatMap fun k =>
  (points X).flatMap fun x => (points X).flatMap fun y =>
  [Zone.left,.middleUp,.middleDown,.right].map (fun d => Scene.mk l r t e f j k x y d)

variable {X all} {a : Answer ι} {l t r : ℚ} {w : Route ι} {j k : ι} {d : Zone}

def ref (X : Instance ι) (a : Answer ι) (l t r : ℚ) (w : Route ι) (j k : ι) (d : Zone) :
    Scene ι :=
  ⟨node X a l,node X a r,t,w.1.head?,w.2.head?,j,k,lower X a j,lower X a k,d⟩

omit [LinearOrder ι] in
theorem lower_mem (X : Instance ι) (a : Answer ι) (j : ι) : lower X a j ∈ points X := by
  apply (mem_sort _).mpr
  have hh : lower X a j ∈ insert 0
      ((a.tasks.filter (fun i => X.Meet j i ∧ a.addr i = 0)).image X.height) := max'_mem _ _
  exact insert_subset_insert _ (image_mono _ (subset_univ _)) hh

theorem ref_mem (ht : t ∈ ends X) (hl : node X a l ∈ states X all)
    (hr : node X a r ∈ states X all)
    (h₁ : ∀ e ∈ w.1, e ∈ edges X all) (h₂ : ∀ e ∈ w.2, e ∈ edges X all) :
    ref X a l t r w j k d ∈ guesses X all := by
  refine List.mem_flatMap.mpr ⟨_,hl,List.mem_flatMap.mpr ⟨_,hr,
    List.mem_flatMap.mpr ⟨_,(mem_sort _).mpr ht,
    List.mem_flatMap.mpr ⟨_,Map.head_mem h₁,List.mem_flatMap.mpr ⟨_,Map.head_mem h₂,
    List.mem_flatMap.mpr ⟨j,(mem_sort _).mpr (mem_univ _),List.mem_flatMap.mpr
      ⟨k,(mem_sort _).mpr (mem_univ _),List.mem_flatMap.mpr ⟨_,lower_mem X a j,
    List.mem_flatMap.mpr ⟨_,lower_mem X a k,List.mem_map.mpr ⟨d,?_,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  cases d <;> simp

omit [Fintype ι] in
theorem ref_correct (hx : lower X a j ≤ upper X a j) (hy : lower X a k ≤ upper X a k)
    (hl : l ≤ X.start j) (hr : X.stop k ≤ r)
    (hj : X.Active j t) (hk : X.Active k t)
    (h₁ : (course X).back.Journey (node X a t) (node X a l) w.1)
    (h₂ : (course X).Journey (node X a t) (node X a r) w.2) :
    (ref X a l t r w j k d).Correct X := by
  have hp := le_min (limits X a j).1 (limits X a k).1
  have hq := max_le (hx.trans (limits X a j).2) (hy.trans (limits X a k).2)
  have he : lower X a j = min (lower X a j) (lower X a k) ∨
      lower X a j = max (lower X a j) (lower X a k) := by
    rcases le_total (lower X a j) (lower X a k) with h|h
    · exact Or.inl (min_eq_left h).symm
    · exact Or.inr (max_eq_left h).symm
  have hf : lower X a k = min (lower X a j) (lower X a k) ∨
      lower X a k = max (lower X a j) (lower X a k) := by
    rcases le_total (lower X a j) (lower X a k) with h|h
    · exact Or.inr (max_eq_right h).symm
    · exact Or.inl (min_eq_right h).symm
  exact ⟨⟨hp,min_le_max,hq,he⟩,⟨hp,min_le_max,hq,hf⟩,h₁.commit.trans h₂.commit.symm,
    congrArg Prod.fst h₁.commit,(hl.trans hj.1).trans_lt (hk.2.trans_le hr),hl,hr,hj,hk⟩

end SAP.Quantitative.Trim.Scene
