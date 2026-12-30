/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostNet

@[expose] public section

/-! Every stored path has as many edges as there are remaining tasks.
Its edge records occur in the union of the corresponding layers. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

namespace Net
variable (B : Net S F)

theorem sub {l : List B.D.Label} {s : B.σ} {p : List B.E}
    (h : B.N.Route l s p) : p ⊆ l.flatMap B.layer := by
  induction l generalizing s p with
  | nil =>
    cases p with
    | nil => simp
    | cons => contradiction
  | cons i l ih =>
    cases p with
    | nil => contradiction
    | cons a p =>
      rw [Network.Route] at h
      intro b hb
      rw [List.flatMap_cons,List.mem_append]
      rcases List.mem_cons.mp hb with rfl|hb
      · exact .inl (List.mem_flatMap.mpr ⟨s,B.N.covered s,h.1⟩)
      exact .inr (ih h.2 hb)

theorem lookup_path {l : List B.D.Label} {s : B.σ} {p : List B.E}
    (hp : (s,p) ∈ B.N.table l) : p = B.N.best l s ∧ s ∈ B.N.vertices := by
  cases l with
  | nil => contradiction
  | cons i l =>
    rw [Network.table] at hp
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [Network.best,Network.table,Network.read_row ht]
    exact ⟨rfl,ht⟩

variable [Code S] [Code F]

def size (l : List B.D.Label) :=
  B.N.vertices.length * (2*(2*bits (B.N.vertices.map B.key)+1 +
    l.length*(2*bits (B.pool l)+1))+1)

theorem row_bits {l u : List B.D.Label} (hu : u <:+ l) :
    bits (B.row (B.N.table u)) ≤ B.size l := by
  apply bits_map (B.N.table_size u)
  rintro ⟨s,p⟩ hp
  obtain ⟨rfl,hs⟩ := B.lookup_path hp
  change bits (B.key s,B.route (B.N.best u s)) ≤ _
  rw [bits_pair]
  have h := B.N.best_route u s
  apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (bits_mem (List.mem_map_of_mem hs (f := B.key)))) _)
  apply bits_map (h.length.le.trans hu.length_le)
  intro a ha
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp (B.sub h ha)
  exact bits_mem (List.mem_map_of_mem
    (List.mem_flatMap.mpr ⟨i,hu.subset hi,he⟩) (f := B.edge))

end Net
end SAP.Runtime
