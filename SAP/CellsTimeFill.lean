/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeTag

@[expose] public section

/-! A single invocation of the DSA cell routine gives all addresses, including zeros for unassigned jobs. -/
namespace SAP.Runtime
open Cells


variable {Ω : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R} {D : Ω → Source}
    {κ : Ω → Type} {cs : ∀ x, List (κ x)} {lo width : ∀ x, κ x → ℚ}
    {group : ∀ x, κ x → List (D x).Label} {f : ∀ x, (D x).Label → Option (κ x)}
    {η : Ω → ℚ}

abbrev HasBoxes (e : Ω → R) (D : Ω → Source) (cs : ∀ x, List (κ x))
    (lo width : ∀ x, κ x → ℚ) (group : ∀ x, κ x → List (D x).Label) :=
  Scan e cs (fun x c => (D x).boxData (lo x c) (width x c) (group x c))

theorem HasBoxes.run (h : HasBoxes e D cs lo width group) (hη : Runs e η)
    (hl : ∀ x, 0 < η x) (hu : ∀ x, η x ≤ 1/32)
    (hr : ∀ x, Ready (D x).X (η x) (lo x) (width x) (group x) (f x)) :
    Runs e (fun x => (D x).coordinates
      (addresses (D x).X (η x) (lo x) (width x) (group x) (f x))
      ((cs x).map (group x)).flatten) := by
  apply ((hη.pair h).call fillAll_time).join.congr
  intro x
  rw [←Source.coordinates_all]
  exact congrArg List.flatten ((hr x).output (D x).index (hl x) (hu x) (cs x))

theorem HasInput.fromTags (h : HasInput e D) {l : ∀ x, List (D x).Label}
    {b : ∀ x, Answer (D x).Label}
    (ht : Runs e (fun x => (D x).coordinates (b x).addr (l x)))
    (hs : ∀ x i, i ∈ l x ↔ i ∈ (b x).tasks) (hz : ∀ x i, i ∉ (b x).tasks → (b x).addr i = 0) :
    HasAnswer e D b := by
  let ctx := read (fun x => (D x).ids) e (fun x => (D x).job)
  let d := fun u : Cursor (fun x => (D x).ids) => D u.w
  have hi : HasJob ctx d (fun u => u.item) := HasJobs.item
  have hh := ht.capture.lookup hi.index
  unfold HasAnswer Source.answer
  apply h.tab
  apply (((hh.equal (.const none)).compl).pair (hh.getD (.const 0))).congr
  intro u
  rw [Source.index_read]
  by_cases hu : u.item ∈ (b u.w).tasks
  · simp [hs,hu]
  simp [hs,hu,hz _ _ hu]

theorem HasBoxes.answer (h : HasBoxes e D cs lo width group) (hd : HasInput e D) (hη : Runs e η)
    (hl : ∀ x, 0 < η x) (hu : ∀ x, η x ≤ 1/32)
    (hr : ∀ x, Ready (D x).X (η x) (lo x) (width x) (group x) (f x))
    (hall : ∀ x c, c ∈ cs x) :
    HasAnswer e D (fun x => ⟨assigned (f x),addresses (D x).X (η x) (lo x) (width x)
      (group x) (f x)⟩) := by
  refine hd.fromTags (l := fun x => ((cs x).map (group x)).flatten) (h.run hη hl hu hr) ?_ ?_
  · intro x i
    simp [List.mem_flatten,hall,(hr x).assigned,assigned_iff]
  intro x i hi
  change i ∉ assigned (f x) at hi
  have hn : f x i = none := by
    cases he : f x i with
    | none => rfl
    | some c => exact (hi ((assigned_iff (f x) i).mpr ⟨c,he⟩)).elim
  simp [addresses,hn]

end SAP.Runtime
