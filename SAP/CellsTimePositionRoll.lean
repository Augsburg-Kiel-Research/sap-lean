/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionBits
public import SAP.CellsPositionRows

@[expose] public section

/-! Two successive tables suffice, with a uniform bit bound on all possible outputs. -/
namespace SAP.Runtime
open Cells



open Position

namespace Source
variable (D : Source) {m : ℕ} (T : Schedule D.X m)
    (r : ℚ) (hr : 2*r < D.X.capacity) (a : ℕ) (V : Plan) (H : Tiny.Layer.Table D.Label)

def positionDepth (a : ℕ) := 2 * Layer.span T a + 1
def positionStage (a i : ℕ) := (Layer.span T a : ℤ) - i
def positionCurrent (i : ℕ) := Layer.roll T r hr a V H (D.positionStage T a i + 1) i
def positionLive (i : ℕ) := D.matrix m (D.positionCurrent T r hr a V H i)

theorem positionInitial : D.positionCurrent T r hr a V H 0 = Tiny.Layer.cache m H := rfl

theorem positionSucc (i : ℕ) :
    D.positionCurrent T r hr a V H (i+1) =
      Tiny.Layer.cache m (fun l u => Layer.entry T r a (D.positionStage T a i) V l u
        (D.positionCurrent T r hr a V H i) hr.le) := by
  have he : D.positionStage T a (i+1) + 1 = D.positionStage T a i := by unfold positionStage; omega
  rw [positionCurrent,he,Layer.roll]
  rfl

theorem positionFixed (i : ℕ) :
    Tiny.Layer.cache m (D.positionCurrent T r hr a V H i) = D.positionCurrent T r hr a V H i := by
  cases i with
  | zero => rw [positionInitial,cache_idem]
  | succ i => rw [positionSucc,cache_idem]

theorem positionComplete :
    D.positionCurrent T r hr a V H (D.positionDepth T a) = Layer.positiveTable T r hr a V H := by
  have he : D.positionStage T a (D.positionDepth T a) + 1 = -(Layer.span T a : ℤ) := by
    unfold positionStage positionDepth
    omega
  rw [positionCurrent,he]
  rfl

def positionCap (c d : ℕ) :=
  bits (0:ℚ) + bits (D.matrix m H) + bits (D.positionArrivals T) +
    bits (D.positionRange T V r a (Layer.span T a)) +
    D.boxBound Quantitative.Cutoff.η (bits (D.positionRange T V r a (Layer.span T a))) c d

theorem positionCurrent_small {c d : ℕ} (rate : FillRate c d) (i : ℕ) (hi : i ≤ D.positionDepth T a) :
    D.Small (D.positionCap T r a V H c d) (D.positionCurrent T r hr a V H i) := by
  induction i with
  | zero =>
    rw [positionInitial]
    intro l u i
    exact (D.cache_bits m H l u i).trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  | succ i ih =>
    rw [positionSucc]
    have hg : -(Layer.span T a:ℤ) ≤ D.positionStage T a i := by unfold positionStage; unfold positionDepth at hi; omega
    have hu : D.positionStage T a i < (Layer.span T a:ℤ)+1 := by unfold positionStage; omega
    apply D.cache_preserves
    · exact D.positionEntry_bits T rate hr.le hg hu (ih (Nat.le_of_succ_le hi))
        (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
    · exact (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

theorem positionLive_bits {c d : ℕ} (rate : FillRate c d) (i : ℕ) (hi : i ≤ D.positionDepth T a) :
    bits (D.positionLive T r hr a V H i) ≤ D.tableSize m (D.positionCap T r a V H c d) :=
  D.table_bits m _ (D.positionCurrent_small T r hr a V H rate i hi)

end Source


end SAP.Runtime
