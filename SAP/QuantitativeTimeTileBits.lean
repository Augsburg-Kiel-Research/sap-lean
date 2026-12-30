/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTiles

@[expose] public section

/-! Tile concatenation copies each endpoint and each address from a single input record. Reachable table rows therefore have polynomial size. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

namespace Sizes
variable (F : Source) (l : List (Tile F.Label))

def limit := bits (l.map (tile F))

def within (t : Tile F.Label) :=
  bits t.l ≤ limit F l ∧ bits t.r ≤ limit F l ∧ ∀ i, bits (t.a.addr i) ≤ limit F l

theorem member {t : Tile F.Label} (ht : t ∈ l) : within F l t := by
  have hh : bits (tile F t) ≤ limit F l := bits_mem (List.mem_map_of_mem ht)
  rw [tile,bits_pair,bits_pair] at hh
  refine ⟨by omega,by omega,?_⟩
  intro i
  have hm : (decide (i ∈ t.a.tasks),t.a.addr i) ∈ F.answer t.a :=
    List.mem_map_of_mem (F.all i)
  have he := bits_mem hm
  rw [bits_pair] at he
  omega

theorem glue {t u : Tile F.Label} (ht : within F l t) (hu : within F l u) :
    within F l (Tile.glue t u) := by
  refine ⟨ht.1,hu.2.1,?_⟩
  intro i
  change bits (if i ∈ t.a.tasks then t.a.addr i else u.a.addr i) ≤ _
  split
  · exact ht.2.2 i
  exact hu.2.2 i

theorem entries (k : ℕ) : ∀ t ∈ Tile.table F.X l k, within F l t := by
  induction k with
  | zero => simp [Tile.table]
  | succ k ih =>
    intro t ht
    rw [Tile.table] at ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have hh := List.argmax_mem (Tile.step_best F.X (Tile.table F.X l k) u)
    rcases List.mem_cons.mp hh with he|he
    · rw [he]; exact member F l hu
    obtain ⟨v,hv,he⟩ := List.mem_map.mp he
    rw [← he]
    exact glue F l (member F l hu) (ih _ (List.mem_filter.mp hv).1)

def rowSize (b n : ℕ) := 2*b+1 + (2*b+1 + n*(2*(3+b)+1))
def total (b n m : ℕ) := m*(2*rowSize b n+1)

theorem row {t : Tile F.Label} (ht : within F l t) :
    bits (tile F t) ≤ rowSize (limit F l) F.ids.length := by
  rw [tile,bits_pair,bits_pair,rowSize]
  apply Nat.add_le_add (by have := ht.1; omega)
  apply Nat.add_le_add (by have := ht.2.1; omega)
  unfold Source.answer Source.tab
  apply bits_map le_rfl
  intro i _
  rw [bits_pair]
  exact Nat.add_le_add (by cases decide (i ∈ t.a.tasks) <;> decide) (ht.2.2 i)

theorem table (k : ℕ) :
    bits ((Tile.table F.X l k).map (tile F)) ≤ total (limit F l) F.ids.length l.length := by
  refine bits_map ?_ (fun t ht => row F l (entries F l k t ht))
  cases k <;> simp [Tile.table]

end Sizes

end Low

end SAP.Runtime
