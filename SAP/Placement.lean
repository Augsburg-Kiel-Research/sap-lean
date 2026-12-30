/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ContactTrim
public import SAP.CutScore

@[expose] public section

/-! A placement records the task, bottom, and witness slot. All branches
of the list use the same name conflict relation. -/
namespace SAP.Contact
open Dissection
variable {ι : Type} (X : Instance ι)

abbrev Raw (ι : Type) := ι × ℚ × ℚ

def good (p : Raw ι) :=
  decide (0 ≤ p.2.1 ∧ p.2.1 + X.height p.1 ≤ X.capacity ∧ X.Active p.1 p.2.2)

abbrev Place := {p : Raw ι // good X p}

def data : Candidates X (Place X) where
  name p := p.val.1
  addr p := p.val.2.1
  nonneg p := (of_decide_eq_true p.property).1
  top p := (of_decide_eq_true p.property).2.1

def address (S G : List ℚ) (i : ι) := G ++ S ++ S.map fun b => X.capacity-b-X.height i

def raw (ids : List ι) (S G : List ℚ) :=
  ids.flatMap fun i => (address X S G i).flatMap fun b =>
    ids.map fun j => (i,b,X.start j)

def candidates (ids : List ι) (S G : List ℚ) : List (Place X) :=
  (raw X ids S G).filterMap fun p => if h : good X p then some ⟨p,h⟩ else none

theorem candidate_count (ids : List ι) (S G : List ℚ) :
    (candidates X ids S G).length ≤
      ids.length*((G.length+S.length+S.length)*ids.length) := by
  apply (List.length_filterMap_le _ _).trans
  simp only [raw,address,List.length_flatMap,List.length_map,List.length_append,
    List.map_const', List.sum_replicate_nat,le_refl]

variable {X} {ids : List ι} {S G : List ℚ} {i j : ι} {a : Answer ι}

theorem mem_candidates (h : i ∈ ids) (hj : j ∈ ids)
    (hb : a.addr i ∈ address X S G i) (hp : good X (i,a.addr i,X.start j)) :
    (⟨(i,a.addr i,X.start j),hp⟩ : Place X) ∈ candidates X ids S G := by
  have hr : (i,a.addr i,X.start j) ∈ raw X ids S G :=
    List.mem_flatMap.mpr ⟨i,h,List.mem_flatMap.mpr ⟨a.addr i,hb,
      List.mem_map.mpr ⟨j,hj,rfl⟩⟩⟩
  exact List.mem_filterMap.mpr ⟨_,hr,by simp [hp]⟩

variable [DecidableEq ι]
theorem listed {b l u : Finset ι} {r : ℚ} (h : Listing X b l u r S G a)
    (hi : i ∈ a.tasks) : a.addr i ∈ address X S G i := by
  rw [h.tasks] at hi
  rcases Finset.mem_union.mp hi with hi|hi
  · rcases Finset.mem_union.mp hi with hi|hi
    · exact List.mem_append_left _ (List.mem_append_left _ (h.large i hi))
    · exact List.mem_append_left _ (List.mem_append_right _ (h.lower i hi).1)
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨_,(h.upper i hi).1,by unfold flip; ring⟩

theorem placement {b l u : Finset ι} {r : ℚ} (h : Listing X b l u r S G a)
    (all : ∀ i, i ∈ ids) (hi : i ∈ a.tasks) (ht : X.Active i (X.start j)) :
    ∃ p ∈ candidates X ids S G, (data X).name p = i ∧ (data X).addr p = a.addr i ∧
      p.val.2.2 = X.start j := by
  have hp : good X (i,a.addr i,X.start j) :=
    decide_eq_true ⟨Rat.cast_nonneg.mp (h.valid.bottom i hi),
      by exact_mod_cast h.valid.top i hi,ht⟩
  exact ⟨_,mem_candidates (all i) (all j) (listed h hi) hp,rfl,rfl,rfl⟩

end SAP.Contact
