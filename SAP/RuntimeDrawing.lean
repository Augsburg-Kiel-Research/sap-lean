/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimePositions

@[expose] public section

/-! # Private clocks, levels and radii -/
namespace SAP.Runtime
open Contact

open Drawing Cells.Fixed Finset

def Source.key (D : Source) : D.Label ↪ Job := ⟨D.job,D.job_inj⟩

private theorem le_fold_min (l : List ℚ) (a b : ℚ) :
    b ≤ l.foldl Min.min a ↔ b ≤ a ∧ ∀ x ∈ l, b ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons,ih]
    simp [and_assoc]

theorem fold_min (l : List ℚ) (a : ℚ) :
    l.foldl Min.min a = (insert a l.toFinset).min' (insert_nonempty _ _) := by
  apply le_antisymm
  · have hm := (le_fold_min l a (l.foldl Min.min a)).mp le_rfl
    apply Finset.le_min'
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hm.1
    · exact hm.2 _ (List.mem_toFinset.mp hx)
  · rw [le_fold_min]
    exact ⟨Finset.min'_le _ _ (mem_insert_self _ _),fun x hx =>
      Finset.min'_le _ _ (mem_insert_of_mem (List.mem_toFinset.mpr hx))⟩

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {l : ∀ x, List (Place (D x).X)} {p : ∀ x, Place (D x).X} {t : Ω → ℚ}

abbrev HasPlace (e : Ω → R) (D : Ω → Source) (p : ∀ x, Place (D x).X) :=
  HasPoint e (fun x => (D x).contact) p

abbrev HasPlaces (e : Ω → R) (D : Ω → Source) (l : ∀ x, List (Place (D x).X)) :=
  HasPoints e (fun x => (D x).contact) l

theorem HasInput.rank (h : HasInput e D) (k : Runs e t) :
    Runs e (fun x => Cells.Fixed.rank (D x).X (t x)) := by
  let ls := fun x => (D x).ids
  let c := read ls e (fun x => (D x).job)
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have ht := Scan.filter h.ids (fun x i => decide ((D x).X.start i < t x))
    (hi.start.lt k.capture)
  apply (HasSet.card (Scan.toSet (a := fun x => (D x).key) ht)).congr
  intro x
  apply congrArg Finset.card
  ext
  simp [Source.all]

theorem HasInput.clock (h : HasInput e D) (k : Runs e t) :
    Runs e (fun x => Time.clock (D x).X (t x)) :=
  (h.rank k).times (h.card.plus (.const 2))

theorem HasPlace.job (h : HasPlace e D p) :
    HasJob e D (fun x => (p x).val.1) := h.fst

theorem HasPlace.time (h : HasPlace e D p) (hd : HasInput e D) :
    Runs e (fun x => Drawing.time (D x).tag (p x)) :=
  (((hd.clock h.snd.snd).plus h.job.index).plus (.const 1)).cast

theorem HasPlace.bot (h : HasPlace e D p) :
    Runs e (fun x => Drawing.bot (p x)) := h.snd.fst

theorem HasPlace.top (h : HasPlace e D p) :
    Runs e (fun x => Drawing.top (p x)) := h.bot.add h.job.height

theorem HasPlace.center (h : HasPlace e D p) :
    Runs e (fun x => Drawing.center (p x)) := h.bot.add (h.job.height.div (.const 2))

theorem HasPlaces.radius (h : HasPlaces e D l) :
    Runs e (fun x => Drawing.radius (l x)) := by
  let c := read l e (fun x => (D x).contact.point)
  let d := read (fun u => l u.w) c (fun u => (D u.w).contact.point)
  have hi : HasPlace c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have hj : HasPlace d (fun u => D u.w.w) (fun u => u.item) := Runs.item _ _ _
  have hq : Runs e (fun x => (l x).flatMap fun i => (l x).map fun j => top i - bot j) := by
    apply Scan.flatMap h
    apply Scan.map h.capture
    exact hi.top.capture.sub hj.bot
  have ht := hq.keep (fun _ q => decide (0 < q)) ((Runs.const 0).lt Runs.slot)
  exact ((ht.foldMin (.const 1)).div (.const 8)).congr fun _ =>
    congrArg (· / 8) (fold_min _ _)

end SAP.Runtime
