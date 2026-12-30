/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSweep

@[expose] public section

/-! # Computing profits and selecting from an arbitrary list of packings -/
namespace SAP.Runtime
open Explicit Turing.MultiTapeTM

namespace Source

variable (D : Source)

theorem value (s : Finset D.Label) :
    (D.ids.map fun i => if i ∈ s then D.X.profit i else 0).sum = D.X.value s := by
  have he : D.ids.toFinset.filter (· ∈ s) = s := by ext; simp [D.all]
  rw [Instance.value,← he,Finset.sum_filter,List.sum_toFinset _ D.nodup]
  simp [D.all]

theorem best_mem (l : List (Answer D.Label)) :
    D.X.best l = Instance.skip ∨ D.X.best l ∈ l := by
  induction l with
  | nil => exact .inl rfl
  | cons i l ih =>
    rw [Instance.best,Instance.better]
    split
    · exact ih.imp_right (List.mem_cons_of_mem _)
    · exact .inr List.mem_cons_self

end Source

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {s t : ∀ x, Answer (D x).Label} {i : ∀ x, (D x).Label}

abbrev HasAnswer (e : Ω → R) (D : Ω → Source) (s : ∀ x, Answer (D x).Label) :=
  Runs e (fun x => (D x).answer (s x))

abbrev HasAnswers (e : Ω → R) (D : Ω → Source) (l : ∀ x, List (Answer (D x).Label)) :=
  Scan e l (fun x => (D x).answer)

theorem HasAnswer.entry (h : HasAnswer e D s) (k : HasJob e D i) :
    Runs e (fun x => (decide (i x ∈ (s x).tasks),(s x).addr (i x))) :=
  ((h.atIndex k.index).getD (.const default)).congr fun x => by rw [Source.answer_index]; rfl

theorem HasAnswer.mark (h : HasAnswer e D s) (k : HasJob e D i) :
    Runs e (fun x => decide (i x ∈ (s x).tasks)) := (h.entry k).fst

theorem HasAnswer.addr (h : HasAnswer e D s) (k : HasJob e D i) :
    Runs e (fun x => (s x).addr (i x)) := (h.entry k).snd

theorem HasAnswer.value (h : HasAnswer e D s) (hd : HasInput e D) :
    Runs e (fun x => (D x).X.value (s x).tasks) := by
  let ctx := read (fun x => (D x).ids) e (fun x => (D x).job)
  let d := fun u : Cursor (fun x => (D x).ids) => D u.w
  have hi : HasJob ctx d (fun u => u.item) := HasJobs.item
  have hs : HasAnswer ctx d (fun u => s u.w) := h.capture
  have hm := hd.tab (fun x j => if j ∈ (s x).tasks then (D x).X.profit j else 0)
    ((hs.mark hi).branch hi.profit (.const 0))
  exact hm.sum.congr fun x => (D x).value (s x).tasks

theorem HasInput.skip (hd : HasInput e D) : HasAnswer e D (fun _ => Instance.skip) := by
  apply hd.tab (fun x j => (decide (j ∈ (Instance.skip : Answer (D x).Label).tasks),
    (Instance.skip : Answer (D x).Label).addr j))
  exact (Runs.const (false,0)).congr fun _ => by simp [Instance.skip]

theorem HasAnswer.better (h : HasAnswer e D s) (k : HasAnswer e D t) (hd : HasInput e D) :
    HasAnswer e D (fun x => (D x).X.better (s x) (t x)) := by
  apply (((h.value hd).le (k.value hd)).branch k h).congr
  intro x
  simp only [Instance.better]
  split <;> rfl

theorem HasAnswers.best {l : ∀ x, List (Answer (D x).Label)}
    (h : HasAnswers e D l) (hd : HasInput e D) :
    HasAnswer e D (fun x => (D x).X.best (l x)) := by
  let state := fun x (u : List (Answer (D x).Label)) => (D x).answer ((D x).X.best u.reverse)
  let ls := fun x => (l x).reverse
  let ctx := stepInput ls e (fun x => (D x).answer) state
  let d := fun t : Tick ls => D t.w
  have step : Runs ctx (fun t => state t.w (t.seen ++ [t.item])) := by
    have old : HasAnswer ctx d (fun t => (d t).X.best t.seen.reverse) := (Runs.input ctx).fst.snd
    have cur : HasAnswer ctx d (fun t => t.item) := (Runs.input ctx).snd
    apply (cur.better old (hd.prior (s := state))).congr
    intro t
    simp [state,d,Instance.best]
  have size := hd.skip.size.add h.size
  refine (Scan.fold (Scan.reverse h) state hd.skip step size ?_).congr ?_
  · intro x u hu
    unfold state
    rcases (D x).best_mem u.reverse with he|hm
    · rw [he]
      exact Nat.le_add_right _ _
    · have hmem : (D x).X.best u.reverse ∈ l x :=
        List.mem_reverse.mp (hu.subset (List.mem_reverse.mp hm))
      exact (bits_mem (List.mem_map_of_mem hmem (f := (D x).answer))).trans
        (Nat.le_add_left _ _)
  · intro x
    simp [state]

end SAP.Runtime
