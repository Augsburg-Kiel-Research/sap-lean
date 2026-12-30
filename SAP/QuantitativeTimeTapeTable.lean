/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTapeStep

@[expose] public section

/-! Bounding and computing the full table of one-sided paths. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R B : Type} [Code R] [Code B]
    {e : Ω → R} {D : Ω → Source} {P : ∀ x, Tape (Tile (D x).Label)}
    {s : ∀ x, Finset (D x).Label} {a b : ∀ x, Option (Tile (D x).Label)}
    {i j : ∀ x, Tile (D x).Label} {t : ∀ x, Time.State (D x).Label}
    {l r : Ω → ℚ} {w : ∀ x, List (Tile (D x).Label)}
    {v : ∀ x, List (List (Tile (D x).Label))}

namespace HasTape
variable {n : Ω → ℕ}

private theorem length_le {D : Source} (P : Tape (Tile D.Label))
    (r : ℚ) (b : Option (Tile D.Label)) (n : ℕ) {w : List (Tile D.Label)}
    (hw : w ∈ P.table r b n) : w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [Tape.table] at hw; simp [hw]
  | succ k ih =>
    rw [Tape.table] at hw
    obtain ⟨a,_,hh⟩ := List.mem_filterMap.mp hw
    have hx := (List.mem_filter.mp (List.argmax_mem hh)).1
    rcases Tape.mem_raw.mp hx with rfl|⟨i,_,_,u,hu,_,rfl⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih hu)

open Turing.MultiTapeTM

theorem table (h : HasTape e D P) (hr : Runs e r) (hb : HasTip e D b) (hn : Runs e n) :
    Chains e D (fun x => (P x).table (r x) (b x) (n x)) := by
  let row := fun x k => ((P x).table (r x) (b x) k).map (chainCode (D x))
  let c := iterInput e n row
  have hc : HasTape c (fun u => D u.w) (fun u => P u.w) :=
    h.pull Lap.w (Runs.input c).fst.fst
  have hg : Chains c (fun u => D u.w)
      (fun u => (P u.w).table (r u.w) (b u.w) u.i) := Runs.prev
  have hi : Runs c (fun u => row u.w (u.i+1)) :=
    hc.step (k := Lap.i) hr.outer hb.outer hg
  have hw := hn.bound.mul (((PolyBounded.const 2).mul h.edges.size).add (.const 1))
  have hs := ((Scan.count h.edges).bound.add (.const 1)).mul
    (((PolyBounded.const 2).mul hw).add (.const 1))
  apply hn.iter row (.const [[]]) hi hs
  intro x k hk
  apply bits_map
  · cases k with
    | zero => simp [Tape.table]
    | succ k => exact Tape.table_size _ _ _ _
  intro y hy
  exact bits_map ((length_le _ _ _ _ hy).trans hk)
    (fun i hi => bits_mem (List.mem_map_of_mem ((Tape.table_spec hy).1.mem _ hi)))

end HasTape
end Low

end SAP.Runtime
