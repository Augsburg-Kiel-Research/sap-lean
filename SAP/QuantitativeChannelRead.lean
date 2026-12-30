/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannel

@[expose] public section

/-!
# Completing the signed scan

Use two artificial boundary levels beyond every limit. A complete
height path reads precisely the underlying time walk at all queries.
-/
namespace SAP.Quantitative.Trim
open Finset Tile Rows
open scoped Time
variable {E : Type}

def Tape.span (D : Tape E) :=
  (insert 0 ((D.edges.map (fun e => |D.limit e|)).toFinset)).max' (insert_nonempty _ _) + 1

theorem Tape.span_pos (D : Tape E) : 0 < D.span :=
  add_pos_of_nonneg_of_pos (le_max' _ _ (mem_insert_self _ _)) one_pos

theorem Tape.range (D : Tape E) {e : E} (he : e ∈ D.edges) :
    -D.span < D.limit e ∧ D.limit e < D.span := by
  apply abs_lt.mp
  exact lt_add_of_le_of_pos (le_max' (insert 0 ((D.edges.map (fun e => |D.limit e|)).toFinset)) |D.limit e| (mem_insert_of_mem
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,he,rfl⟩)))) one_pos

theorem Tape.complete {D : Tape E} {xs : List E} {m : ℚ}
    (h : D.Walk D.start none xs) (hm : D.span ≤ m) :
    D.Section (-m) m D.start none xs := by
  have hn := D.span_pos.trans_le hm
  refine ⟨by linarith only [hn],h,?_,by simp [Tape.boundary],?_,List.mem_cons_self⟩
  · intro e he
    have hh := h.first List.mem_cons_self
    have heq : D.start = some e := he
    rw [heq,Tape.ends] at hh
    have hem : e ∈ D.edges := by simpa using hh
    exact (neg_le_neg hm).trans_lt (D.range hem).1
  · exact fun _ he => (D.range (h.mem _ he)).2.le.trans hm

namespace Channel
variable {ι : Type} [LinearOrder ι] [Fintype ι] (C : Channel ι) (D : Tape (Tile ι))

def initial := if C.reversed then none else D.start
def final := if C.reversed then D.start else none

theorem complete {xs : List (Tile ι)} {m : ℚ} (h : D.Walk D.start none xs) (hm : D.span ≤ m) :
    (C.survey D).Path (-m) m (C.initial D) (C.final D) xs := by
  have hs := Tape.complete h hm
  unfold survey initial final
  split
  · change D.Section (-m) (- -m) _ _ xs
    rw [neg_neg]
    exact hs
  · exact hs

theorem walk {xs : List (Tile ι)} {m : ℚ}
    (h : (C.survey D).Path (-m) m (C.initial D) (C.final D) xs) : D.Walk D.start none xs := by
  unfold survey initial final at h
  split at h
  · change D.Section (-m) (- -m) _ _ xs at h
    exact h.walk
  · change D.Section _ _ _ _ xs at h
    exact h.walk

theorem read (xs : List (Tile ι)) (z : ℚ) :
    (C.survey D).atHeight (C.initial D) (C.final D) xs z = D.see none xs (C.signed z) := by
  unfold survey initial final signed
  split <;> rfl

theorem pay_eq (xs : List (Tile ι)) : (C.survey D).pay xs = D.pay xs := by
  unfold survey; split <;> rfl

theorem short (xs : List (Tile ι)) : (C.survey D).short xs ↔ xs.length ≤ D.bound := by
  unfold survey; split <;> rfl

variable {X : Instance ι} {C} {all : Finset ι} {M : Map (Tile ι) (Time.State ι)}
    {b : Time.State ι} {e : Option (Tile ι)} {es : List (Tile ι)} {i : ι} {z : ℚ}

theorem passes (h : C.Correct X) (hl : 0 ≤ z) (hr : z ≤ C.extent X)
    (hs : ∀ t ∈ es, t ∈ C.list X all)
    (he : ∀ t ∈ es, Time.meets X i t → Time.meets X C.extreme t)
    (hp : es.Pairwise fun u v => Time.meets X i v → Time.meets X i u) :
    let T := C.tape X all M b e
    (∀ t ∈ (C.survey T).atHeight (C.initial T) (C.final T) es z, ¬ Time.meets X i t) ↔
      ∀ t ∈ es, Time.meets X i t → Time.openAt X (C.coord z) t := by
  dsimp only
  rw [C.read,Tape.reading _ _ _ _ hp]
  have hw (t : Tile ι) (ht : t ∈ es) (hi : Time.meets X i t) :=
    check h hl hr ((of_decide_eq_true (List.mem_filter.mp (hs t ht)).2) (he t ht hi))
  exact ⟨fun g t ht hi => (hw t ht hi).mp (g t ht hi),
    fun g t ht hi => (hw t ht hi).mpr (g t ht hi)⟩

end Channel
end SAP.Quantitative.Trim
