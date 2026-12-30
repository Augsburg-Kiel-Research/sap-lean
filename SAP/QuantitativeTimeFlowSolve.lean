/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowAdvance
public import SAP.QuantitativeTimeFlowRound

@[expose] public section

/-! Running the final table scan from the smallest suffix to the full sorted list of levels. -/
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

variable [DecidableEq A]
attribute [local irreducible] Layers.next Layers.compile

open Rows.Bands

private theorem reverse_sub {xs ys : List ℤ} (h : xs <+: ys.reverse) :
    List.Sublist xs.reverse ys := by
  simpa only [List.reverse_reverse] using h.reverse.sublist

theorem HasFlow.compile (h : HasFlow e F) (hp : ∀ x, (F x).Positive) :
    HasStore e F (fun x => (F x).stage (F x).L.tags) := by
  let tags := fun x => (F x).L.tags.reverse
  let row := fun x (u : List ℤ) => (F x).row ((F x).stage u.reverse)
  let c := stepInput tags e (fun _ z => z) row
  have hc : HasFlow c (fun u => F u.w) := h.pull Tick.w (Runs.input c).fst.fst
  have hn : Runs c (fun u => u.item) := Runs.current
  have hi : Runs e (fun x => row x []) := by
    apply h.base.congr
    intro x
    simp only [row,List.reverse_nil,Flow.stage_nil]
  have hg : HasStore c (fun u => F u.w) (fun u => (F u.w).stage u.seen.reverse) := Runs.before
  have hl (u : Tick tags) : 0 ≤ lo (F u.w).D.X u.item :=
    (F u.w).lower (hp _) u.item (List.mem_reverse.mp u.mem)
  have hk : Runs c (fun u => row u.w (u.seen ++ [u.item])) := by
    have hh := hc.next hg (fun u => ⟨_,(F u.w).stage_safe (hp _) _ (reverse_sub u.pre)⟩) hn hl
    apply hh.congr
    intro u
    simp only [row,List.reverse_append,List.reverse_singleton,List.singleton_append,
      Flow.stage_cons _ _ _ (hl u)]
  obtain ⟨b,hb,hh⟩ := h.coordBound
  have hs : Scan e tags (fun _ z => z) := h.tags.reverse.records
  have he : Runs e (fun x => row x (tags x)) := by
    refine Scan.fold hs row hi hk (h.rowLimit hb) ?_
    intro x u hu
    exact (F x).row_bits _ _ ((F x).stage_compact (hp _) _ (hh x).1
      (hh x).2 _ (reverse_sub hu))
  apply he.congr
  intro x
  simp only [row,tags,List.reverse_reverse]

theorem HasFlow.solve (h : HasFlow e F) (hp : ∀ x, (F x).Positive) :
    HasSomeSol e F (fun x => (F x).L.solve (F x).L.tags) :=
  HasStore.read (h.compile hp) (s := fun _ => none) (t := fun _ => none)
    (.const []) (.const [])

end Low

end SAP.Runtime
