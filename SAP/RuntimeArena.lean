/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimePolicy

@[expose] public section

/-! # Encoding every move of the graph-dependent policy -/
namespace SAP.Runtime
open Cells Cells.Planner Policy


abbrev StateCode (S : Type) := List (S × ClockCode)
abbrev Payload (F : Type) := List F × Picks

namespace Arena
variable {S F : Type} (P : Arena S F) {m : ℕ} (C : Fixed.Config P.D.X m P.k)

def stateKey : Graph.State C P.σ ↪ StateCode S :=
  singletonKey (P.key.prodMap (Clocks.state C.n m P.k))

def saved (w : Graph.W P.D.Label P.E P.k) : Payload F :=
  (w.1.map P.edge,P.D.picks P.k w.2)

def legal (a : Graph.Move C P.σ P.E) :=
  0 ≤ a.z ∧ ∀ d w,
    P.saved (a.remember d w) =
      ((P.saved (a.remember false ([],[]))).1 ++ (P.saved w).1,
       (P.saved (a.remember false ([],[]))).2 ++ (P.saved w).2)

theorem legal_stage (i : P.D.Label) (s : Graph.State C P.σ) (a : Graph.Move C P.σ P.E)
    (ha : a ∈ leaves (Graph.stage C P.G i s)) : P.legal C a := by
  cases s with
  | none =>
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨le_rfl,fun _ _ => rfl⟩
  | some s =>
    rcases s with ⟨v,q⟩
    rw [Graph.stage,leaves_options] at ha
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨e,_,h⟩ := List.mem_flatMap.mp h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨le_rfl,fun _ _ => rfl⟩
      · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
        exact ⟨C.z_nonneg i c,fun _ _ => rfl⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨le_rfl,fun _ _ => rfl⟩

variable [DecidableEq P.σ]

abbrev book : Book (StateCode S) CoordCode (Payload F) where
  σ := Graph.State C P.σ
  β := Fin P.k × P.D.Label
  α := Graph.W P.D.Label P.E P.k
  key := P.stateKey C
  ref := P.D.ref P.k
  payload a := P.saved (a.remember false ([],[]))
  states := Graph.states C P.G
  cover := Graph.states_cover C P.G
  coords := P.D.coords P.k
  once := P.D.coords_nodup P.k
  every := P.D.coords_cover P.k
  η := C.η
  cost := C.U / (Scale.padded C.η C.N : ℚ)^4
  terminal := Graph.terminal C
  stages := Graph.stages C P.G C.T.ids.reverse
  valid := by
    intro l hl s a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact (P.legal_stage C i s a ha).1

theorem edges_emitted :
    (P.book C).Emits (fun w => w.1.map P.edge) Prod.fst := by
  intro l hl s a ha d w
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  exact congrArg Prod.fst ((P.legal_stage C i s a ha).2 d w)

theorem picks_emitted :
    (P.book C).Emits (fun w => P.D.picks P.k w.2) Prod.snd := by
  intro l hl s a ha d w
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  exact congrArg Prod.snd ((P.legal_stage C i s a ha).2 d w)

end Arena
end SAP.Runtime
