/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Placement
public import SAP.CellsFixedPath

@[expose] public section

/-! No perturbation of input times is needed. Spread the start ranks
apart and reserve one integer strictly inside each slot for each name.
Even rational endpoints with very small gaps use a quadratic range. -/
namespace SAP.Contact.Time
open Cells.Fixed Dissection
variable {ι : Type} [Fintype ι] (X : Instance ι)

def unit (ι : Type) [Fintype ι] := Fintype.card ι + 2
def clock (t : ℚ) : ℕ := rank X t * unit ι

theorem monotone {t u : ℚ} (h : t ≤ u) : clock X t ≤ clock X u :=
  Nat.mul_le_mul_right _ (rank_mono X h)

theorem step (i : ι) {t : ℚ} (h : X.start i < t) :
    clock X (X.start i) + unit ι ≤ clock X t := by
  have := Nat.mul_le_mul_right (unit ι) ((rank_lt X i).mpr h)
  simpa only [clock,Nat.succ_mul] using this

theorem limit (t : ℚ) : clock X t ≤ Fintype.card ι * unit ι :=
  Nat.mul_le_mul_right _ (Finset.card_le_univ _)

def body (i : ι) : Span where
  lo := clock X (X.start i)
  hi := (clock X (X.stop i):ℚ)-1
  valid := by
    have h := step X i (X.valid i)
    unfold unit at h
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show clock X (X.start i)+1 ≤ clock X (X.stop i) by omega)

theorem before (i j : ι) : (body X i).lo ≤ (body X j).hi ↔ X.start i < X.stop j := by
  simp only [body,le_sub_iff_add_le]
  constructor
  · intro h
    have hh : clock X (X.start i)+1 ≤ clock X (X.stop j) := by exact_mod_cast h
    exact lt_of_not_ge (fun e => by have := monotone X e; omega)
  · intro h
    have he := step X i h
    unfold unit at he
    exact_mod_cast (show clock X (X.start i)+1 ≤ clock X (X.stop j) by omega)

theorem meet (i j : ι) :
    (∃ x, (body X i).Has x ∧ (body X j).Has x) ↔ X.Meet i j := by
  constructor
  · rintro ⟨x,hi,hj⟩
    exact ⟨(before X i j).mp (hi.1.trans hj.2),(before X j i).mp (hj.1.trans hi.2)⟩
  · intro h
    exact ⟨max (body X i).lo (body X j).lo,
      ⟨le_max_left _ _,max_le (body X i).valid ((before X j i).mpr h.2)⟩,
      ⟨le_max_right _ _,max_le ((before X i j).mpr h.1) (body X j).valid⟩⟩

variable (tag : ι ↪ Fin (Fintype.card ι))
def instant (i : ι) (t : ℚ) : ℕ := clock X t + (tag i).val + 1

theorem inside (i : ι) (t : ℚ) :
    clock X t < instant X tag i t ∧ instant X tag i t + 1 < clock X t + unit ι := by
  unfold instant unit
  have := (tag i).isLt
  omega

theorem slot (i j k : ι) :
    (body X j).Has (instant X tag i (X.start k)) ↔ X.Active j (X.start k) := by
  have h := inside X tag i (X.start k)
  simp only [body,Span.Has,le_sub_iff_add_le]
  suffices (clock X (X.start j) ≤ instant X tag i (X.start k) ∧
      instant X tag i (X.start k) + 1 ≤ clock X (X.stop j)) ↔ X.Active j (X.start k) by
    exact_mod_cast this
  constructor
  · intro he
    constructor
    · by_contra! h'
      have := step X k h'
      omega
    · by_contra! h'
      have := monotone X h'
      omega
  · rintro ⟨hl,hr⟩
    have := monotone X hl
    have := step X k hr
    omega

theorem unique {i j k l : ι}
    (h : instant X tag i (X.start k) = instant X tag j (X.start l)) : i = j := by
  have a := inside X tag i (X.start k)
  have b := inside X tag j (X.start l)
  have he : X.start k = X.start l := by
    rcases lt_trichotomy (X.start k) (X.start l) with hl|hl|hl
    · have := step X k hl
      omega
    · exact hl
    · have := step X l hl
      omega
  apply tag.injective
  apply Fin.ext
  unfold instant at h
  rw [he] at h
  omega

end SAP.Contact.Time
