/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedData

@[expose] public section

/-! The menu and rank list use only single and pair slacks, the band radius and the compressed clock. -/
namespace SAP.Runtime
open Cells


open Mixed Mixed.Controls Cells.Levels
open scoped Low
set_option synthInstance.maxSize 1024

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MixedCase} {g : Ω → ℤ}
    {s t : ∀ x, (P x).State} {u : ∀ x, Fin (P x).m}
    {b : ∀ x, (P x).Arc} {f : ∀ x, (P x).Frame}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).Item}
    {d : Ω → Bool} {z : ∀ x, Option (P x).Item}
    {es : ∀ x, List (P x).Arc}
    {r : ∀ x, (P x).Row} {rs : ∀ x, List (P x).Row}

private theorem sorted_attach (s : Finset ℚ) :
    (s.attach.sort (· ≤ ·)).map Subtype.val = s.sort (· ≤ ·) := by
  have hh : ((s.attach.sort (· ≤ ·)).map Subtype.val).SortedLT := by
    rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    exact s.attach.sortedLT_sort.pairwise
  apply hh.eq_of_mem_iff s.sortedLT_sort
  intro i
  simp

theorem HasMixed.slots (h : HasMixed e P) :
    Runs e (fun x => (Menu.slots (P x).D.X (P x).r).sort (· ≤ ·)) :=
  Low.Rationals.sorted (HasSet.insert (Low.widths h.schedule.data) h.radius)

theorem HasMixed.cards (h : HasMixed e P) :
    Scan e (fun x => (P x).C.cards) (fun x => (P x).item) := by
  have hs : Scan e (fun x => (Menu.slots (P x).D.X (P x).r).attach.sort (· ≤ ·))
      (fun _ => Subtype.val) := h.slots.congr fun x => (sorted_attach _).symm
  exact h.schedule.ids.product (hs.product
    (h.schedule.times.finRange.product (Runs.const (2*Tiny.trial.n+1)).finRange))

theorem HasMixed.choices (h : HasMixed e P) :
    Scan e (fun x => none :: (P x).C.cards.map some) (fun x => (P x).opt) := by
  apply Scan.cons _ (i := fun _ => none) (.const [])
  apply Scan.mapTo h.cards
  exact (Runs.item _ _ _).single

theorem HasMixed.frames (h : HasMixed e P) :
    Scan e (fun x => (P x).C.frames) (fun x => (P x).frame) := by
  unfold Controls.frames
  dsimp only
  apply Scan.mapTo (h.choices.product h.choices)
  exact Runs.item _ _ _

theorem HasMixed.vertices (h : HasMixed e P) :
    Scan e (fun x => (P x).N.vertices) (fun x => (P x).key) :=
  (h.schedule.times.plus (.const 1)).finRange.product h.frames

theorem HasMixed.ranks (h : HasMixed e P) :
    Runs e (fun x => ((P x).F.indices (P x).a).sort (· ≤ ·)) := by
  have hr := h.slots.select (fun x v => Tiny.group (P x).a (Tiny.level v))
    (Runs.slot.level.group h.shift.capture)
  apply ((Runs.const 0).cons hr).sortZ.congr
  intro x
  apply congrArg (fun s : Finset ℤ => s.sort (· ≤ ·))
  ext j
  simp [Profile.indices,MixedCase.F,Controls.profile,MixedCase.C,Menu.controls]

theorem HasMixed.bottom (h : HasMixed e P) :
    Runs e (fun x => (P x).F.bottom (P x).a) := by
  apply (h.ranks.headD (.const 0)).congr
  intro x
  have hs : ((P x).F.indices (P x).a).Nonempty := Finset.insert_nonempty _ _
  have hl : 0 < ((P x).F.indices (P x).a).sort.length := by
    rw [Finset.length_sort]
    exact Finset.card_pos.mpr hs
  apply Eq.trans _ (Finset.min'_eq_sorted_zero (h := hs)).symm
  exact (show ∀ l : List ℤ, ∀ h : 0 < l.length, l.headD 0 = l[0]'h from by
    rintro (_|⟨j,l⟩) h
    · exact (Nat.not_lt_zero 0 h).elim
    · rfl) _ hl

end SAP.Runtime
