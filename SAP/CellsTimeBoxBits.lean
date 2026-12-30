/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeStack

@[expose] public section

/-! A uniform address bound for arbitrary packed subsets. Only the original job records and cell data enter this bound. -/
namespace SAP.Runtime
open Cells


open Fixed.Config

def FillRate (c d : ℕ) :=
  ∀ input : ℚ × Cells.Record, bits (fill input) ≤ c*(bits input+1)^d

theorem fill_rate : ∃ c d : ℕ, FillRate c d :=
  fill_time.polyBounded_length.exists_le

namespace Source
variable (D : Source)

def tagBound :=
  D.ids.length * (2*bits (D.ids.map D.boxTag)+1)

def boxBound (η : ℚ) (b c d : ℕ) :=
  bits (0:ℚ) + c*(2*bits η+1 + (2*b+1 + D.tagBound)+1)^d

theorem cell_input (η : ℚ) {y v : ℚ} {b : ℕ} (h : bits (y,v) ≤ b)
    {l : List D.Label} (hl : l.Nodup) :
    bits (η,D.boxData y v l) ≤ 2*bits η+1 + (2*b+1 + D.tagBound) := by
  rw [bits_pair,boxData,bits_pair]
  apply Nat.add_le_add_left
  apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) _)
  exact bits_map (hl.length_le_of_subset (fun i _ => D.all i)) (fun i _ =>
    bits_mem (List.mem_map_of_mem (D.all i)))

variable {m k : ℕ} {B : Board D.X m k} {η : ℚ} {b c d : ℕ}

theorem cell_bits (h : FillRate c d) (hb : ∀ t, bits (B.lo t,B.width t) ≤ b)
    (hl : 0 < η) (hu : η ≤ 1/32) {f : D.Label → Option (Fin k)}
    (hr : Ready D.X η B.lo B.width (B.group f) f) (i : D.Label) :
    bits (addresses D.X η B.lo B.width (B.group f) f i) ≤ D.boxBound η b c d := by
  cases he : f i with
  | none =>
    rw [addresses,he]
    exact Nat.le_add_right _ _
  | some t =>
    let w := (η,D.boxData (B.lo t) (B.width t) (B.group f t))
    have hi := (hr.assigned t i).mpr he
    rw [hr.eq hi]
    have hm : (D.index i,addressAt D.X.toInstance η (B.lo t) (B.width t) (B.group f t) i) ∈
        fill w := by
      unfold w boxData boxTag
      rw [fill_eq D.X.toInstance D.index hl hu (hr.positive t).le (hr.nodup t) (hr.small t)]
      exact List.mem_map_of_mem hi
    have hh := bits_mem hm
    rw [bits_pair] at hh
    have he := D.cell_input η (hb t) (hr.nodup t)
    refine ((Nat.le_add_left _ _).trans hh).trans ((h w).trans ?_)
    exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right he _) d)).trans
      (Nat.le_add_left _ _)

end Source

end SAP.Runtime
