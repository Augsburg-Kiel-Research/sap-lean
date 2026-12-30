/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepRun

@[expose] public section

/-! The local transition table. Every option is a private chain. Its endpoints, reward, per-slot flags and arrival records are separate data. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells


abbrev Vertex (ι : Type) := Fence ι × ℕ × Bool

structure Tile (ι α : Type) (m : ℕ) where
  src : Vertex ι
  dst : Vertex ι
  dates : List (Fin m)
  info : Fin m → Reading ι
  higher : Option (Block ι)
  credit : ℚ
  saved : α

structure Book (ι α : Type) (m : ℕ) where
  side : Bool
  query : Bool
  R : ℚ
  a : ℕ
  g : ℤ
  l : ℕ
  u : ℕ
  start : Vertex ι
  goal : Vertex ι
  tiles : List (Tile ι α m)

namespace Book
open Path.Sweep (Here)
variable {ι α : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (C : Book ι α m)

abbrev Index := Fin C.tiles.length
abbrev Arc := C.Index × Fin m
abbrev count := (Palette.palette C.R C.a C.g).card

def vertices := C.start :: C.goal :: (C.tiles.map Tile.src ++ C.tiles.map Tile.dst)
abbrev State := {s : Vertex ι // s ∈ C.vertices}
def node : C.State := ⟨C.start,List.mem_cons_self⟩
def entry (i : C.Index) : C.State := ⟨(C.tiles.get i).src,List.mem_cons_of_mem _
  (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (List.get_mem _ _))))⟩
def exitNode (i : C.Index) : C.State := ⟨(C.tiles.get i).dst,List.mem_cons_of_mem _
  (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem _ _))))⟩

def row (i : C.Index) : Chains.Row C.State C.Arc :=
  ⟨C.entry i,(C.tiles.get i).dates.map fun t => (i,t),(C.tiles.get i).credit⟩

def ts := (List.finRange m).filter fun t => decide (C.l ≤ t.val ∧ t.val ≤ C.u)
def info (e : C.Arc) := (C.tiles.get e.1).info e.2
def cell (c : Fin C.count) : Cell := (Palette.index C.R C.a C.g c).val
def charge (is : List C.Index) := (is.map fun i => (C.tiles.get i).credit).sum
def emit (is : List C.Index) := is.flatMap fun i => (C.row i).steps
def timeline (is : List C.Index) := is.flatMap fun i => (C.tiles.get i).dates

def sequence : Vertex ι → List C.Index → Prop
  | s,[] => s = C.goal
  | s,i::is => (C.tiles.get i).src = s ∧ (C.tiles.get i).dates ≠ [] ∧
      sequence (C.tiles.get i).dst is

variable [DecidableEq ι]

def survey := decode T C.l C.u C.a C.g C.start.1 C.goal.1

def program : SlotGraph ι C.State C.Arc m C.count 0 where
  start := C.node
  accepts s := decide (s.val = C.goal)
  vertices := C.vertices.attach
  covered _ := List.mem_attach _ _
  edges _ _ := []
  time := Prod.snd
  timestamp _ _ _ h := False.elim (List.not_mem_nil h)
  dst e := C.exitNode e.1
  allow i _ := static T C.query (C.survey T) C.l C.u i
  offer e c := decide ((C.info e).free X C.side (C.cell c))
  witness _ _ := false
  reward _ := 0

def arrival : Arrival ι C.Arc C.Arc C.count where
  states := List.finRange C.tiles.length ×ˢ List.finRange m
  covered _ := List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
  observe := id
  allow i e _ := ((C.info e).entry (C.tiles.get e.1).higher).allow T C.query i

def keep (_ : C.Arc) := false

theorem sizes :
    (C.program T).vertices.length = 2+2*C.tiles.length ∧
    (C.arrival T).states.length = C.tiles.length*m := by
  constructor
  · have hh : C.vertices.attach.length = C.vertices.length := List.length_attach
    simp only [vertices,List.length_cons,List.length_append,List.length_map] at hh
    exact hh.trans (by omega)
  simp only [arrival,List.length_product,List.length_finRange]

end Book
end Scene
end SAP.Quantitative.Saturation
