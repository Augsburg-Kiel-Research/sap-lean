/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PrivateTime

@[expose] public section

/-! A rational shrinkage simultaneously separates touching bodies and
retains every strict overlap. Only candidate endpoints enter its value. -/
namespace SAP.Contact.Drawing
open Dissection Finset
variable {ι : Type} {X : Instance ι}

def bot (p : Place X) := p.val.2.1
def height (p : Place X) := X.height p.val.1
def top (p : Place X) := bot p + height p
def center (p : Place X) := bot p + height p/2

theorem floor (p : Place X) : 0 ≤ bot p := (data X).nonneg p
theorem ceiling (p : Place X) : top p ≤ X.capacity := (data X).top p
theorem positive (p : Place X) : 0 < height p := X.pos _

def gaps (L : List (Place X)) :=
  insert 1 (((L.flatMap fun p => L.map fun q => top p - bot q).filter (0 < ·)).toFinset)

def radius (L : List (Place X)) := (gaps L).min' (insert_nonempty _ _) / 8

variable {L : List (Place X)} {p q : Place X}

theorem radius_pos (L : List (Place X)) : 0 < radius L := by
  apply div_pos _ (by norm_num)
  rcases mem_insert.mp ((gaps L).min'_mem (insert_nonempty _ _)) with h | h
  · rw [h]; norm_num
  · exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2

theorem room (hp : p ∈ L) (hq : q ∈ L) (h : bot q < top p) : 8*radius L ≤ top p-bot q := by
  rw [radius,mul_div_cancel₀ _ (by norm_num : (8:ℚ) ≠ 0)]
  apply min'_le
  exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,decide_eq_true (sub_pos.mpr h)⟩))

theorem thick (hp : p ∈ L) : 8*radius L ≤ height p := by
  have hh : bot p < top p := lt_add_of_pos_right _ (positive p)
  simpa [top] using room hp hp hh

def vertical (L : List (Place X)) (p : Place X) (hp : p ∈ L) : Span where
  lo := bot p+radius L
  hi := top p-radius L
  valid := by unfold top; linarith [thick hp,radius_pos L]

def bar (L : List (Place X)) (p : Place X) (hp : p ∈ L) : Span where
  lo := min (vertical L p hp).lo (height p/2)
  hi := (vertical L p hp).hi
  valid := (min_le_left _ _).trans (vertical L p hp).valid

theorem middle (hp : p ∈ L) : (vertical L p hp).Has (center p) := by
  simp only [Span.Has,vertical,top,center]
  constructor <;> linarith [thick hp,radius_pos L]

theorem overlaps (hp : p ∈ L) (hq : q ∈ L) :
    (vertical L q hq).lo ≤ (vertical L p hp).hi ↔ bot q < top p := by
  simp only [vertical]
  exact ⟨fun h => by linarith [radius_pos L],fun h => by linarith [room hp hq h,radius_pos L]⟩

theorem contains (hp : p ∈ L) {x : ℚ} (h : (vertical L p hp).Has x) :
    (bar L p hp).Has x :=
  ⟨(min_le_left _ _).trans h.1,h.2⟩

theorem outside (hp : p ∈ L) {x : ℚ} (h : (bar L p hp).Has x)
    (hn : ¬(vertical L p hp).Has x) :
    height p/2 ≤ x ∧ x < center p := by
  have lt : x < (vertical L p hp).lo := lt_of_not_ge (fun e => hn ⟨e,h.2⟩)
  exact ⟨(min_le_iff.mp h.1).resolve_left lt.not_ge,lt.trans_le (middle hp).1⟩

/-- Only the higher of two copies has to reach the lower one. Thus
each identity bar can end at its own drawn top. -/
theorem name (hp : p ∈ L) (hq : q ∈ L) (hn : p.val.1 = q.val.1)
    (le : center q ≤ center p) :
    ∃ x, (bar L p hp).Has x ∧ (vertical L q hq).Has x := by
  have he : height p = height q := congrArg X.height hn
  refine ⟨center q,⟨?_,le.trans (middle hp).2⟩,middle hq⟩
  apply (min_le_right _ _).trans
  unfold center
  linarith [floor q]

end SAP.Contact.Drawing
