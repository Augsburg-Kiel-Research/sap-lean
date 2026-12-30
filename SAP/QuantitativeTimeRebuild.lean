/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeReference

@[expose] public section

/-!
# Rebuilding the rows selected by a path

A free point propagates through a join if it is free throughout the
part of each tile met by the job.
-/
namespace SAP.Quantitative.Trim.Time
open Finset Tile Rows
variable {ι : Type} [LinearOrder ι] {X : Instance ι}
    {t u : Tile ι} {i j : ι} {z : ℚ}

theorem last (h : Follows X t u) (ht : Sound X t) (hu : Sound X u) :
    front X (glue t u).a u.r = front X u.a u.r := by
  ext ⟨i,y⟩
  rw [mem_front,mem_front]
  constructor
  · rintro ⟨hi,h₁,h₂,he⟩
    have hh := (mem_union.mp hi).elim
      (fun hi => (h.right ht hi (h.1.trans_lt (hu.lt.trans h₂))).1) id
    exact ⟨hh,h₁,h₂,(h.addr ht hu hh).symm.trans he⟩
  · rintro ⟨hi,h₁,h₂,he⟩
    exact ⟨mem_union_right _ hi,h₁,h₂,(h.addr ht hu hi).trans he⟩

def Free (X : Instance ι) (i : ι) (z : ℚ) (t : Tile ι) :=
  ∀ j ∈ t.a.tasks, ∀ q, X.Active i q → X.Active j q → t.l ≤ q → q < t.r →
    (t.a.addr j = 0 → X.height j ≤ z) ∧ (t.a.addr j ≠ 0 → z ≤ t.a.addr j)

omit [LinearOrder ι] in
theorem free_edge (h : meets X i t → openAt X z t) : Free X i z t := by
  intro j hj q hi _ hl hr
  have he := h ⟨hi.1.trans_lt hr,hl.trans_lt hi.2⟩
  exact ⟨fun hz => le_trans (le_max' _ _ (mem_insert_of_mem
    (mem_image_of_mem X.height (mem_filter.mpr ⟨hj,hz⟩)))) he.1,
    fun hz => he.2.trans (min'_le _ _ (mem_insert_of_mem
      (mem_image_of_mem t.a.addr (mem_filter.mpr ⟨hj,hz⟩))))⟩

theorem Free.glue (h : Follows X t u) (ht : Sound X t) (hu : Sound X u)
    (ft : Free X i z t) (fu : Free X i z u) : Free X i z (Tile.glue t u) := by
  intro j hj q hi ha hl hr
  rcases lt_or_ge q u.l with he|he
  · have hh : j ∈ t.a.tasks := (mem_union.mp hj).elim id (fun hz =>
      (h.left hu hz (ha.1.trans_lt he)).1)
    have hm : (Tile.glue t u).a.addr j = t.a.addr j := ite_eq_left hh
    rw [hm]
    exact ft _ hh _ hi ha hl (he.trans_eq h.1.symm)
  · have hh : j ∈ u.a.tasks := (mem_union.mp hj).elim (fun hz =>
      (h.right ht hz (h.1.trans_lt (he.trans_lt ha.2))).1) id
    rw [h.addr ht hu hh]
    exact fu _ hh _ hi ha he hr

omit [LinearOrder ι] in
theorem Free.point (h : Free X i z t) (hl : t.l ≤ X.start i) (hr : X.stop i ≤ t.r)
    (hb : 0 ≤ z) (hu : z ≤ X.capacity) : lower X t.a i ≤ z ∧ z ≤ upper X t.a i := by
  have f (j : ι) (hj : j ∈ t.a.tasks) (hm : X.Meet i j) :=
    h j hj (max (X.start i) (X.start j)) ⟨le_max_left _ _,max_lt (X.valid i) hm.2⟩
      ⟨le_max_right _ _,max_lt hm.1 (X.valid j)⟩ (hl.trans (le_max_left _ _))
        ((max_lt (X.valid i) hm.2).trans_le hr)
  constructor
  · apply max'_le
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    obtain ⟨hj,hm,he⟩ := mem_filter.mp hj
    exact (f j hj hm).1 he
  · apply le_min'
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    obtain ⟨hj,hm,he⟩ := mem_filter.mp hj
    exact (f j hj hm).2 he

def build : List (Tile ι) → Tile ι
  | [] => ⟨0,0,⟨∅,fun _ => 0⟩⟩
  | [e] => e
  | e::f::es => glue e (build (f::es))

structure Realized (X : Instance ι) (all : Finset ι) (s d : State ι)
    (es : List (Tile ι)) : Prop where
  sound : Sound X (build es)
  first : (course X).src (build es) = s
  last : (course X).dst (build es) = d
  disjoint : Disjoint all (build es).a.tasks
  pay : Tile.pay X (build es) = toll X es
  free : ∀ i z, (∀ e ∈ es, meets X i e → openAt X z e) → Free X i z (build es)

end SAP.Quantitative.Trim.Time
