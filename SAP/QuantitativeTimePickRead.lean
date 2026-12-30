/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimePickArc

@[expose] public section

/-! Reading the chosen task labels and the minimum-depth announcements. -/
namespace SAP.Runtime
open Finset

variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {I : Ω → Type} [∀ x, LinearOrder (I x)] {e : Ω → R} {a : ∀ x, I x ↪ A}
    {s : ∀ x, Finset (I x)}

theorem Sorts.minimum [Inhabited A] [DecidableEq A] (h : Sorts e a)
    (hs : HasSet e a s) (hm : ∀ x, (s x).Nonempty) :
    Runs e (fun x => a x ((s x).min' (hm x))) := by
  let c := setRead s e a
  have hi : Runs c (fun u => a u.w u.item) := HasSet.item
  have ht : HasSet c (fun u => a u.w) (fun u => s u.w) := hs.capture
  let p := fun u : Cursor (fun u : Cursor (fun x => ordered (a x) (s x)) =>
    ordered (a u.w) (s u.w)) => u.w.w
  have hh := HasSet.forallMem ht (fun u j => u.item ≤ j)
    (h.le p (Runs.input e).capture.capture hi.capture HasSet.item)
  have he := HasSet.filter hs (fun x i => ∀ j ∈ s x, i ≤ j) hh
  apply HasSet.only he (i := fun x => (s x).min' (hm x))
  · exact fun x => mem_filter.mpr ⟨min'_mem _ _,fun _ hj => min'_le _ _ hj⟩
  · intro x i hi
    obtain ⟨hn,hk⟩ := mem_filter.mp hi
    exact le_antisymm (hk _ (min'_mem _ _)) (min'_le _ _ hn)



open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Cells
variable {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {s : ∀ x, Finset (D x).Label} {p : ∀ x, Uniform.Slot (D x).X.capacity}
open Path.Sweep
set_option synthInstance.maxSize 8192
attribute [local instance 2100] Finset.decidableDforallFinset
attribute [local instance] Path.Board.choiceOrder

variable {v w : ∀ x, Edge (D x).Label}
    {V : ∀ x, Finset (Edge (D x).Label)} {k : ∀ x, (D x).Label → Bool}
    {u : ∀ x, Finset (Choice (D x))} {r : Ω → Finset ℚ}
variable {i j : ∀ x, Pick (D x)}
    {U : ∀ x, Finset (Pick (D x))}
set_option maxHeartbeats 1500000
variable {a : ∀ x, (D x).Label}

theorem HasPick.listed (hi : HasPick e D i) :
    Jobs e D (fun x => Path.Board.listed (i x)) := by
  apply (Scan.toSet (a := fun x => (D x).key) hi.name).congr
  intro x
  dsimp only [Path.Board.listed]
  cases Path.name (i x) <;> simp

theorem HasPick.same (hi : HasPick e D i) (ha : HasJob e D a) :
    Runs e (fun x => decide (Path.name (i x) = some (a x))) := by
  apply (hi.snd.equal ha.single).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change (singletonKey (D x).key) (Path.name (i x)) = (singletonKey (D x).key) (some (a x)) ↔ _
  exact (singletonKey (D x).key).injective.eq_iff

theorem Picks.labels (h : Picks e D U) :
    Jobs e D (fun x => Path.Board.labels (U x)) :=
  HasSet.biUnion h _ Picks.item.listed

theorem Picks.depth (h : Picks e D U) (ha : HasJob e D a)
    (T : ∀ x, Schedule (D x).X (m x)) (k : ∀ x, (D x).Label → Bool)
    (u : ∀ x, Finset (Choice (D x))) (r : Ω → Finset ℚ) :
    Runs e (fun x => (board (T x) (k x) (u x) (r x)).depth (U x) (a x)) := by
  let c := visitP e D U
  have hi : HasPick c (fun u => D u.w) (fun u => u.item) := Picks.item
  have hh := HasSet.filter h (fun x i => Path.name i = some (a x)) (hi.same ha.capture)
  apply Runs.split (HasSet.nonempty hh)
  · apply ((sortPicks D e).pull Subtype.val (Runs.input _)
      |>.minimum (hh.reindex Subtype.val) (fun y => y.property)).fst.snd.fst.congr
    intro x
    unfold Path.Board.depth
    rw [dite_eq_left x.property]
    rfl
  · apply (Runs.const 0).congr
    intro x
    unfold Path.Board.depth
    rw [dite_eq_right x.property]

end Low

end SAP.Runtime
