/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeStack

@[expose] public section

/-! The cache is idempotent and a uniform bound on the address lengths controls every table entry. -/
namespace SAP.Runtime
open Cells


open Tiny

theorem cached_at {ι : Type} (H : Layer.Table ι) (m l u : ℕ) :
    Layer.cache m H l u = if l ≤ m ∧ u ≤ m then H l u else Instance.skip := by
  by_cases hl : l < m+1
  · by_cases hu : u < m+1
    · simp [Layer.cache,Layer.matrix,List.getElem?_map,hl,hu,Nat.le_of_lt_succ hl,
        Nat.le_of_lt_succ hu]
    · have h : ¬u ≤ m := by omega
      simp [Layer.cache,Layer.matrix,List.getElem?_map,hl,h,hu]
  · have h : ¬l ≤ m := by omega
    simp [Layer.cache,Layer.matrix,List.getElem?_map,h,hl]

theorem cache_idem {ι : Type} (H : Layer.Table ι) (m : ℕ) :
    Layer.cache m (Layer.cache m H) = Layer.cache m H := by
  funext l u
  rw [cached_at,cached_at]
  split <;> rfl

namespace Source
variable (D : Source)

def Small (b : ℕ) (H : Layer.Table D.Label) := ∀ l u i, bits ((H l u).addr i) ≤ b

def tableSize (m b : ℕ) :=
  (m+1)*(2*((m+1)*(2*(D.ids.length * (2*(3+b)+1))+1))+1)

theorem table_bits (m b : ℕ) {H : Layer.Table D.Label} (h : D.Small b H) :
    bits (D.matrix m H) ≤ D.tableSize m b := by
  apply bits_map (Layer.size m H).1.le
  intro row hr
  apply bits_map ((Layer.size m H).2 row hr).le
  intro a ha
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  exact D.answer_bits _ _ (h l u)

theorem cache_bits (m : ℕ) (H : Layer.Table D.Label) :
    D.Small (bits (0 : ℚ) + bits (D.matrix m H)) (Layer.cache m H) := by
  intro l u i
  rw [cached_at]
  split
  · next h =>
      have hl : l ∈ List.range (m+1) := List.mem_range.mpr (Nat.lt_succ_of_le h.1)
      have hu : u ∈ List.range (m+1) := List.mem_range.mpr (Nat.lt_succ_of_le h.2)
      apply (D.addr_bits _ i).trans
      apply le_trans _ (Nat.le_add_left _ _)
      have hr : (List.range (m+1)).map (H l) ∈ Layer.matrix m H :=
        List.mem_map_of_mem hl
      exact (bits_mem (List.mem_map_of_mem (List.mem_map_of_mem hu (f := H l))
        (f := D.answer))).trans (bits_mem (List.mem_map_of_mem hr))
  · exact Nat.le_add_right _ _

end Source

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source} {m b : Ω → ℕ}

theorem HasInput.tableSize (h : HasInput e D) (hm : Runs e m) (hb : Runs e b) :
    Runs e (fun x => (D x).tableSize (m x) (b x)) := by
  let scale := fun {n : Ω → ℕ} (ht : Runs e n) => ((Runs.const 2).times ht).plus (.const 1)
  have length := hm.plus (.const 1)
  exact length.times (scale (length.times (scale (h.num.times (scale ((Runs.const 3).plus hb))))))

end SAP.Runtime
