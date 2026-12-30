/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeEntryBits

@[expose] public section

/-! The entire recurrence can be evaluated with two matrices of polynomial bit length. -/
namespace SAP.Runtime
open Cells


open Tiny

namespace Source
variable (D : Source) {m : ℕ} (T : Schedule D.X m)
    (r : ℚ) (hr : 2*r < D.X.capacity) (a : ℕ) (H : Layer.Table D.Label)

def depth (a : ℕ) := 2 * Layer.span T a + 1
def stage (a i : ℕ) := (Layer.span T a : ℤ) - i
def current (i : ℕ) := Layer.roll T r hr a H (D.stage T a i + 1) i
def liveTable (i : ℕ) := D.matrix m (D.current T r hr a H i)

theorem initial : D.current T r hr a H 0 = Layer.cache m H := rfl

theorem next (i : ℕ) :
    D.current T r hr a H (i+1) =
      Layer.cache m (fun l u => Layer.entry T r a (D.stage T a i) l u
        (D.current T r hr a H i) hr.le) := by
  have he : D.stage T a (i+1) + 1 = D.stage T a i := by unfold stage; omega
  rw [current,he,Layer.roll]
  rfl

theorem fixed (i : ℕ) :
    Layer.cache m (D.current T r hr a H i) = D.current T r hr a H i := by
  cases i with
  | zero => rw [initial,cache_idem]
  | succ i => rw [next,cache_idem]

theorem complete :
    D.current T r hr a H (D.depth T a) = Layer.positiveTable T r hr a H := by
  have he : D.stage T a (D.depth T a) + 1 = -(Layer.span T a : ℤ) := by
    unfold stage depth
    omega
  rw [current,he]
  rfl

def cap (c d : ℕ) :=
  bits (0:ℚ) + bits (D.matrix m H) + bits (D.arrivals T) +
    D.boxBound Quantitative.Cutoff.η (bits (D.panelRange T r a (Layer.span T a))) c d

theorem current_small {c d : ℕ} (rate : FillRate c d) (i : ℕ) (hi : i ≤ D.depth T a) :
    D.Small (D.cap T r a H c d) (D.current T r hr a H i) := by
  induction i with
  | zero =>
    rw [initial]
    intro l u i
    exact (D.cache_bits m H l u i).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  | succ i ih =>
    rw [next]
    have hg : -(Layer.span T a:ℤ) ≤ D.stage T a i := by unfold stage; unfold depth at hi; omega
    have hu : D.stage T a i < (Layer.span T a:ℤ)+1 := by unfold stage; omega
    apply D.cache_preserves
    · exact D.entry_bits T rate hr.le hg hu (ih (Nat.le_of_succ_le hi))
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
    · exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

theorem live_bits {c d : ℕ} (rate : FillRate c d) (i : ℕ) (hi : i ≤ D.depth T a) :
    bits (D.liveTable T r hr a H i) ≤ D.tableSize m (D.cap T r a H c d) :=
  D.table_bits m _ (D.current_small T r hr a H rate i hi)

end Source

end SAP.Runtime
