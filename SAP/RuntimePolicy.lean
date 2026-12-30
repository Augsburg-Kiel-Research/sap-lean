/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeNext
public import SAP.CostWitness

@[expose] public section

/-! # Encoding the objective and cell histories of a finite policy -/
namespace SAP.Runtime
open Cells Cells.Planner Policy

abbrev CoordCode := ℕ × Job
abbrev PickCode := Job × ℕ
abbrev Picks := List PickCode

theorem leaves_options {σ β α : Type} (a : Action σ β α) (l : List (Action σ β α)) :
    leaves (options a l) = l ++ [a] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [options,leaves,ih]

namespace Source
variable (D : Source) (k : ℕ)

def coords := (List.finRange k).product D.ids

theorem coords_nodup : (D.coords k).Nodup :=
  (List.nodup_finRange k).product D.nodup

theorem coords_cover (j : Fin k × D.Label) : j ∈ D.coords k := by
  rcases j with ⟨c,i⟩
  exact List.mem_product.mpr ⟨List.mem_finRange _,D.all i⟩

def ref : (Fin k × D.Label) ↪ CoordCode where
  toFun p := (p.1.val,D.job p.2)
  inj' _ _ h := Prod.ext (Fin.ext (Prod.mk.inj h).1) (D.job_inj (Prod.mk.inj h).2)

def pick (p : D.Label × Fin k) : PickCode := (D.job p.1,p.2.val)

def picks (l : Fixed.Config.History D.Label k) := l.map (D.pick k)

variable {m k : ℕ} (C : Fixed.Config D.X m k)

theorem fixed_rule (i : D.Label) (s : C.State) (a : C.A) (ha : a ∈ leaves (C.stage i s)) :
    0 ≤ a.z ∧ ∀ d w, D.picks k (a.remember d w) =
      D.picks k (a.remember false []) ++ D.picks k w := by
  cases s with
  | none =>
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨le_rfl,fun _ _ => rfl⟩
  | some q =>
    rw [Fixed.Config.stage,leaves_options] at ha
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      exact ⟨C.z_nonneg i c,fun _ _ => rfl⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨le_rfl,fun _ _ => rfl⟩

abbrev fixedBook : Book (List ClockCode) CoordCode Picks where
  σ := C.State
  β := Fin k × D.Label
  α := Fixed.Config.History D.Label k
  key := clockKey C
  ref := D.ref k
  payload a := D.picks k (a.remember false [])
  states := C.states
  cover := C.covered
  coords := D.coords k
  once := D.coords_nodup k
  every := D.coords_cover k
  η := C.η
  cost := C.U / (Scale.padded C.η C.N : ℚ)^4
  terminal := C.terminal
  stages := C.stages C.T.ids.reverse
  valid := by
    intro l hl s a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact (D.fixed_rule C i s a ha).1

theorem fixed_emits :
    (D.fixedBook C).Emits (D.picks k) id := by
  intro l hl s a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  exact (D.fixed_rule C i s a ha).2

end Source

end SAP.Runtime
