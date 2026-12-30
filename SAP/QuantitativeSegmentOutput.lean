/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSegmentLabels

@[expose] public section

/-!
# Reading a layered path as a placement

Each small body respects its entire announced lifetime. At an
overlap with an explicit row task it is above that task, even when
the sweep edge there is at a coarser scale than its own.
-/
namespace SAP.Quantitative.Path.Sweep
open Finset Cells Rows
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι} {m : ℕ}
    {T : Schedule X m} {ok : ι → Bool} {items : Finset (Item ι)} {levels : Finset ℚ}
    {xs : List (Node T ok items levels)}

def project (xs : List (Node T ok items levels)) := xs.toFinset.image Subtype.val

omit [Fintype ι] in
theorem mem_project (e : Edge ι) :
    e ∈ project xs ↔ ∃ f ∈ xs, f.val = e := by simp [project]

theorem projected (h : (layers T ok items levels).Chain none none xs) :
    (board T ok items levels).Route (project xs) := by
  constructor
  · intro e he
    obtain ⟨f,_,rfl⟩ := (mem_project _).mp he
    exact f.property
  · intro e he f hf ht
    obtain ⟨a,ha,rfl⟩ := (mem_project _).mp he
    obtain ⟨b,hb,rfl⟩ := (mem_project _).mp hf
    exact congrArg Subtype.val (h.same ha hb ht)
  · ext t
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨e,he,rfl⟩
      obtain ⟨e',_,rfl⟩ := (mem_project _).mp he
      exact (mem_filter.mp e'.property).2.1
    · intro ht
      obtain ⟨e,he,eq⟩ := h.filled (t := t) (Nat.zero_le _) ht
      exact ⟨e,(mem_project _).mpr ⟨e,he,rfl⟩,eq⟩
  · intro e he f hf ht
    obtain ⟨a,ha,rfl⟩ := (mem_project _).mp he
    obtain ⟨b,hb,rfl⟩ := (mem_project _).mp hf
    exact h.connect ha hb ht

theorem projected_weight (h : (layers T ok items levels).Chain none none xs) :
    (project xs).sum (reward T) = (layers T ok items levels).weight xs := by
  rw [project,sum_image (Subtype.val_injective.injOn),List.sum_toFinset _ h.nodup]
  rfl

def output (x : Layers.Solution ι (Node T ok items levels)) :=
  combine (explicit (project x.route)) x.body.tasks x.body.addr

theorem output_spec {x : Layers.Solution ι (Node T ok items levels)} {l : List ℤ}
    (h : (layers T ok items levels).Correct none none l l x) :
    X.Valid (output x) ∧ X.value (output x).tasks = (layers T ok items levels).value x := by
  have hp := projected h.chain
  rw [Layers.value,← projected_weight h.chain,← explicit_reward hp]
  apply combine_valid (lo := x.body.addr) (w := X.height) (explicit_valid hp) h.valid
  intro i hi
  obtain ⟨hu,_,n,_,hn,hb,ht⟩ := h.eligible _ hi
  refine ⟨i,⟨?_,?_⟩,le_rfl,le_rfl⟩
  · intro hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    exact Bool.false_ne_true ((live_limits hp hy).1.symm.trans hu)
  · intro j hj hm
    right
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    obtain ⟨t,ht',ia,ja⟩ := together T hm
    obtain ⟨e,he,rfl⟩ := layer hp ht'
    obtain ⟨f,hf,rfl⟩ := (mem_project _).mp he
    have hg := (checked hp he).2.2.2.1 _ (persists hp hy he ja.1 ja.2)
    have hw : Tiny.pow2 n ≤ level f.val :=
      tag_room (i := i) (by linarith only [hb,ht]) (hn.min f hf ia)
    rw [atName_eq hp hy]
    exact hg.2.2.2.2.trans ((sub_le_sub_left hw _).trans hb)

end SAP.Quantitative.Path.Sweep
