/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeUniform

@[expose] public section

/-! Constant row groups and the associated uniform packing step. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Cells
variable {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {s : ∀ x, Finset (D x).Label} {p : ∀ x, Uniform.Slot (D x).X.capacity}
attribute [local instance 2100] Finset.decidableDforallFinset
variable {a : ∀ x, Answer (D x).Label} {i : ∀ x, (D x).Label} {z : Ω → ℚ × ℚ}

theorem fixedWindow (hd : HasInput e D) (ha : HasAnswer e D a) (hi : HasJob e D i) :
    Runs e (fun x => decide (Rows.Runs.Fixed (D x).X (a x) (i x))) := by
  let c := visit e D (fun x => (a x).tasks)
  have hk : HasJob c (fun u => D u.w) (fun u => i u.w) := hi.capture
  have hj : HasJob c (fun u => D u.w) (fun u => u.item) := Jobs.item
  unfold Rows.Runs.Fixed
  refine HasSet.forallMem (tasks ha hd) (fun x j => (D x).X.Meet (i x) j → Rows.Encloses (D x).X j (i x)) ?_
  unfold Rows.Encloses
  exact (hk.meet hj).imp ((hj.start.le hk.start).conj (hk.stop.le hj.stop))

theorem windowKey (hd : HasInput e D) (ha : HasAnswer e D a) (hi : HasJob e D i) :
    Runs e (fun x => Rows.Runs.key (D x).X (a x) (i x)) :=
  (row_lower hd ha hi).pair (row_upper hd ha hi)

theorem Jobs.fixed (h : Jobs e D s) (hd : HasInput e D) (ha : HasAnswer e D a) :
    Jobs e D (fun x => Rows.Runs.eligible (D x).X (a x) (s x)) :=
  HasSet.filter h _ (fixedWindow hd.capture ha.capture Jobs.item)

theorem Jobs.group (h : Jobs e D s) (hd : HasInput e D) (ha : HasAnswer e D a)
    (hz : Runs e z) : Jobs e D (fun x => Rows.Runs.group (D x).X (a x) (s x) (z x)) :=
  HasSet.filter (h.fixed hd ha) _ ((windowKey hd.capture ha.capture Jobs.item).equal hz.capture)

theorem Timing.step (h : Timing e D T) (hs : Jobs e D s) (ha : HasAnswer e D a) (hz : Runs e z) :
    HasAnswer e D (fun x => Rows.Runs.step (T x) (a x) (s x) (z x)) := by
  let ok := fun x => 0 ≤ (z x).1 ∧ (z x).1 < (z x).2 ∧ (z x).2 ≤ (D x).X.capacity
  apply Runs.split (p := ok) (((Runs.const 0).le hz.fst).conj ((hz.fst.lt hz.snd).conj
    (hz.snd.le h.data.capacity)))
  · let slot := fun x : Subtype ok => (⟨(z x).1,(z x).2-(z x).1,sub_pos.mpr x.property.2.1,
      x.property.1,by linarith only [x.property.2.2]⟩ : Uniform.Slot (D x).X.capacity)
    have ht := h.pull (fun x : Subtype ok => x.val) (Runs.input _)
    apply (ht.uniform (p := slot) ((hs.group h.data ha hz).reindex Subtype.val)
      ((hz.snd.sub hz.fst).reindex Subtype.val) (hz.fst.reindex Subtype.val)).congr
    intro x
    dsimp only [Rows.Runs.step]
    rw [dite_eq_left x.property]
  · apply (h.data.skip.reindex Subtype.val).congr
    intro x
    dsimp only [Rows.Runs.step]
    rw [dite_eq_right x.property]

end Low

end SAP.Runtime
