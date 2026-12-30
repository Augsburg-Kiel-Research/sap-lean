/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepInterval

@[expose] public section

/-! Recover the explicit names and rational addresses directly from the selected frames. The first actual slot suffices for each address. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [DecidableEq ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


def assignedNames (m : ℕ) (F : Parcel ι) :=
  (range m).biUnion fun t => (F.frame t).names

def storedBase (D : Job X m) (F : Parcel ι) (i : ι) :=
  let e := F.frame (D.T.first i)
  if e.tall.Nonempty ∧ ∃ d ∈ e.tall, d.id = i then
    ∑ d ∈ e.tall, d.label.main
  else ∑ f ∈ e.floor.filter (fun f => f.tag.id = i), f.tag.label.bottom

def readLabels (D : Job X m) (F : Parcel ι) : Answer ι :=
  ⟨assignedNames m F,fun i =>
    if D.side then r X i - storedBase D F i else storedBase D F i⟩

def result (D : Job X m) (F : Parcel ι) := concat (readLabels D F) F.answer

theorem projection_zero {T : Schedule X m} {R : ℚ} :
    L.projection T R w 0 t = L.stream T R w t := by
  dsimp only [projection,Frame.visible]
  rw [filter_true_of_mem (fun f _ => (X.pos _).le)]

theorem FitsRow.names (h : FitsRow D 0 0 m F L w) :
    assignedNames m F = L.H ∪ L.F := by
  have he (t : ℕ) (ht : t < m) : (F.frame t).names = L.paid w t := by
    rw [h.agree _ (Nat.zero_le _) ht]
    exact projection_names h.sample.witnesses (fun _ _ _ => (X.pos _).le)
  ext i
  constructor
  · intro hi
    obtain ⟨t,ht,hi⟩ := mem_biUnion.mp hi
    rw [he _ (mem_range.mp ht)] at hi
    exact (mem_filter.mp hi).1
  intro hi
  have ht : w i < m := by
    rcases mem_union.mp hi with hi|hi
    · exact (h.sample.witnesses.tall _ hi).1.2.trans_lt (D.T.ends _)
    exact (h.sample.witnesses.floor _ hi).1.2.trans_lt (D.T.ends _)
  exact mem_biUnion.mpr ⟨w i,mem_range.mpr ht,by rw [he _ ht]; exact mem_filter.mpr ⟨hi,rfl⟩⟩

theorem FitsRow.base (h : FitsRow D 0 0 m F L w) {i : ι} (hi : i ∈ L.H ∪ L.F) :
    storedBase D F i = L.base i := by
  let t := D.T.first i
  have ht : t < m := (D.T.length i).trans_lt (D.T.ends _)
  have he := h.agree _ (Nat.zero_le _) ht
  have hh : Here D.T i t := ⟨le_rfl,D.T.length _⟩
  let e := L.projection D.T D.R w 0 t
  have ha : (e.tall.Nonempty ∧ ∃ d ∈ e.tall, d.id = i) ↔ i ∈ L.H := by
    constructor
    · rintro ⟨_,d,hd,rfl⟩
      obtain ⟨j,hj,rfl⟩ := projection_tall.mp hd
      exact hj.1
    intro hi
    have hm : L.tallTag i (w i) ∈ e.tall := projection_tall.mpr ⟨i,⟨hi,hh⟩,rfl⟩
    exact ⟨⟨_,hm⟩,_,hm,rfl⟩
  dsimp only [storedBase]
  rw [he]
  change (if e.tall.Nonempty ∧ ∃ d ∈ e.tall, d.id = i then _ else _) = _
  simp only [ha,Scene.base]
  split
  next hh' =>
    have hm : L.tallTag i (w i) ∈ e.tall := projection_tall.mpr ⟨i,⟨hh',hh⟩,rfl⟩
    have ho : e.tall.card ≤ 1 := projection_tall_size h.sample.physical.toFeasible
    rw [sum_eq_single_of_mem _ hm (fun d hd hn => False.elim
      (hn (card_le_one.mp ho _ hd _ hm)))]
    rfl
  next hn =>
    have hf := (mem_union.mp hi).resolve_left hn
    have hm : (e.floor.filter fun f => f.tag.id = i) = {L.crossing D.T D.R i (w i) t} := by
      ext f
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hf,he⟩
        obtain ⟨j,hj,_,_,rfl⟩ := projection_floor.mp hf
        change j = i at he
        rw [he]
      rintro rfl
      exact ⟨projection_floor.mpr ⟨i,hf,extended_here _ _ hh,(X.pos _).le,rfl⟩,rfl⟩
    change (∑ f ∈ e.floor.filter fun f => f.tag.id = i, f.tag.label.bottom) = _
    rw [hm,sum_singleton]
    rfl

end Scene
end SAP.Quantitative.Saturation
