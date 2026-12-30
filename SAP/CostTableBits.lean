/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPool

@[expose] public section

/-! Row and table bounds count the actual binary encodings, including the state keys. -/
namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}

namespace Book
variable [Code S] (B : Book S J H) {ms : List B.Round} {r : Planner.Row B.σ}

omit [Code S] in
theorem tabulated (hr : r ∈ build B.terminal B.states ms) :
    ∃ f, r = tabulate B.states f := by
  induction ms with
  | nil => exact ⟨_,List.mem_singleton.mp hr⟩
  | cons m l ih =>
    rw [build] at hr
    rcases List.mem_cons.mp hr with he|hr
    · exact ⟨_,he⟩
    exact ih hr

def cellSize := 2*bits B.keys+1+sizeBound B.stages.length (digits B.pool)
def rowSize := B.states.length*(2*B.cellSize+1)
def tableSize := (B.stages.length+1)*(2*B.rowSize+1)

theorem row_bits (hl : ms <:+ B.stages) (hr : r ∈ build B.terminal B.states ms) :
    bits (B.line r) ≤ B.rowSize := by
  apply bits_map (row_width B.terminal B.states ms r hr).le
  rintro ⟨s,v⟩ hv
  obtain ⟨n,hn,hv'⟩ := bounded_entry B.cover (fun s => common (B.terminal_in s))
    (fun m (hm : m ∈ ms) => B.costs (hl.subset hm)) hr s
  have he : Planner.read r s = v := by
    obtain ⟨f,rfl⟩ := B.tabulated hr
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact read_table hi f
  rw [he] at hv'
  change bits (B.key s,v) ≤ B.cellSize
  rw [bits_pair, cellSize]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (bits_mem (List.mem_map_of_mem (B.cover s) (f := B.key)))) _)
    ((entry_bits hv').trans (size_mono (hn.trans hl.length_le) _))

theorem table_bits (hl : ms <:+ B.stages) :
    bits (B.table ms) ≤ B.tableSize := by
  apply bits_map
  · rw [rows_length]; exact Nat.add_le_add_right hl.length_le 1
  · exact fun _ => B.row_bits hl

end Book
end SAP.Runtime.Policy
