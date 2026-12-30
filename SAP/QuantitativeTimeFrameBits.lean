/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFrameBound

@[expose] public section

/-! A polynomial bound on all intermediate weight tables and return stacks. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Policy Cells.Planner
set_option synthInstance.maxSize 512
namespace Frame
variable {D : Source} {s : Finset (Choice D)} {q : Frame D} {n : ℕ}
open Turing.MultiTapeTM

def budget (k b d : ℕ) :=
  2 * (k * (2 * (2*b+1 + sizeBound 0 d)+1)) + 1 + k * (2*b+1)

theorem budget_bound {k b d : Ω → ℕ} (hk : Bound e k) (hb : Bound e b) (hd : Bound e d) :
    Bound e (fun x => budget (k x) (b x) (d x)) := by
  have hh : Bound e (fun x => sizeBound 0 (d x)) :=
    (((PolyBounded.const 2).mul ((((hd.add (.const 1)).mul (.const 1)).add hd).add (.const 1))).add
      ((hd.mul (.const 1)).add (.const 1))).add (.const 3)
  have hm := ((PolyBounded.const 2).mul hb).add (.const 1)
  exact (((PolyBounded.const 2).mul (hk.mul (((PolyBounded.const 2).mul (hm.add hh)).add
    (.const 1)))).add (.const 1)).add (hk.mul hm)

theorem costs (h : Good s n q) (hn : n ≤ s.card) :
    bits q.record ≤ budget s.card (bits (pack (mark D) s)) (digits (profits D)) := by
  rw [record,bits_pair,budget]
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) le_rfl) ?_
  · change bits ((ordered (records D) q.graph).map (records D)) ≤ _
    refine bits_map (by
      rw [ordered_length]
      exact card_image_le.trans (card_le_card h.subset)) ?_
    rintro ⟨i,r⟩ hi
    obtain ⟨hm,rfl⟩ := graph_iff.mp ((mem_ordered _ _ _).mp hi)
    change bits (mark D i,q.pay i) ≤ _
    rw [bits_pair]
    refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _
      (bits_mem ((packed_mem _ _ _).mpr (h.subset hm)))) le_rfl) ?_
    apply entry_bits
    simpa only [zero_add,pow_one,one_mul] using (h.money i hm).2
  · exact bits_map (h.len.trans hn) fun i hi =>
      bits_mem ((packed_mem _ _ _).mpr (h.old i hi))

end Frame
end Low

end SAP.Runtime
