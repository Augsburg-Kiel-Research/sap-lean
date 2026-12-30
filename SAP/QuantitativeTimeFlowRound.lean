/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowCap

@[expose] public section

/-! Maintaining route length and coordinate bounds across all suffixes of the ordered levels. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {F : Ω → Flow A}
    {i j : ∀ x, (F x).E}
    {s t : ∀ x, Option (F x).E} {n : Ω → ℤ}
    {l : ∀ x, List (F x).E} {v : ∀ x, (F x).Sol}
    {b : ∀ x, Option (F x).Sol} {g : ∀ x, (F x).Table}

open Rows.Bands
namespace Flow
variable (P : Flow A)

abbrev Positive := ∀ i, 0 ≤ lo P.D.X (P.L.tag i)
def stage (r : List ℤ) := Layers.read (P.L.compile r)

omit [Code A] in
theorem lower (hp : P.Positive) (n : ℤ) (hn : n ∈ P.L.tags) : 0 ≤ lo P.D.X n := by
  obtain ⟨i,rfl⟩ := (Layers.mem_tags n).mp hn
  exact hp i

omit [Code A] in
theorem stage_safe (hp : P.Positive) (r : List ℤ) (hr : List.Sublist r P.L.tags) :
    P.L.Safe r (P.stage r) := by
  have hh : P.L.tags.Pairwise (· < ·) := (sortedLT_sort _).pairwise
  exact (P.L.compile_spec _ (hh.sublist hr) (fun n hn => P.lower hp n (hr.subset hn))).1

omit [Code A] in
theorem stage_nil : P.stage [] = P.L.base := by
  rw [stage,Layers.compile,Layers.read_store]

omit [Code A] in
theorem stage_cons (n : ℤ) (r : List ℤ) (hl : 0 ≤ lo P.D.X n) :
    P.stage (n::r) = P.L.next n hl (P.stage r) := by
  rw [stage,Layers.compile,dite_eq_left hl,Layers.read_store]
  rfl

omit [Code A] in
theorem fill_coord (g : P.Table) (b : ℕ) (hg : P.Compact b g) (hb : bits (0:ℚ) ≤ b)
    (s t : Option P.E) (l : List P.E) (i : P.D.Label) :
    bits ((Layers.fill g s t l).body.addr i) ≤ b := by
  rw [← P.fill_eq g s t l]
  exact (P.fold_bound g b hg hb _ _ _).2 i

attribute [local irreducible] Slots.Trial.band Layers.fill

omit [Code A] in
theorem stage_compact (hp : P.Positive) (b : ℕ) (hb : bits (0:ℚ) ≤ b)
    (hh : P.CoordBound b) (r : List ℤ) (hr : List.Sublist r P.L.tags) :
    P.Compact b (P.stage r) := by
  induction r with
  | nil =>
    intro s t v hv
    refine ⟨P.route_bound (P.stage_safe hp _ hr) hv,?_⟩
    rw [P.stage_nil] at hv
    unfold Layers.base at hv
    split at hv
    · obtain rfl := Option.some.inj hv
      exact fun _ => hb
    · contradiction
  | cons n r ih =>
    have hn := hr.subset (show n ∈ n::r from List.mem_cons_self)
    have hr' := (List.sublist_cons_self n r).trans hr
    intro s t v hv
    refine ⟨P.route_bound (P.stage_safe hp _ hr) hv,?_⟩
    rw [P.stage_cons n r (P.lower hp _ hn)] at hv
    simp only [Layers.next] at hv
    split at hv
    · obtain rfl := Option.some.inj hv
      intro i
      simp only [Layers.attach,combine]
      split
      · exact P.fill_coord _ _ (ih hr') hb _ _ _ i
      · exact hh _ _ (P.stage_safe hp _ hr') s t n hn _ i
    · contradiction

end Flow

end Low

end SAP.Runtime
