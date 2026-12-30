/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowProject

@[expose] public section

/-! Decoding the marked path, and selecting between the two unknown-row algorithms. -/
namespace SAP.Runtime
open Finset Quantitative Cells
namespace Low
open Path.Sweep
set_option synthInstance.maxSize 8192
attribute [local instance 2100] Finset.decidableDforallFinset
attribute [local instance] Path.Board.choiceOrder

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {k : ∀ x, (D x).Label → Bool}
    {u : ∀ x, Finset (Choice (D x))} {r : Ω → Finset ℚ}

private theorem decode {I : Ω → Type} {A : Type} [Code A] {a : ∀ x, I x → A}
    {q : ∀ x, Option (I x)} (hd : HasInput e D) (hs : HasMaybe e a q)
    (out : ∀ x, I x → Answer (D x).Label)
    (ho : HasAnswer (read (fun x => (q x).toList) e a) (fun u => D u.w)
      (fun u => out u.w u.item)) :
    HasAnswer e D (fun x => (q x).elim Instance.skip (out x)) := by
  apply (HasMaybe.elim hs hd.skip (fun x v => (D x).answer (out x v)) ho).congr
  intro x
  dsimp only
  cases q x <;> rfl

private theorem answerOfSolution (hd : HasInput e D)
    {q : ∀ x, Option (problem D T k u r x).Sol}
    (hs : HasSomeSol e (problem D T k u r) q) :
    HasAnswer e D (fun x => (q x).elim Instance.skip
      (Path.Sweep.output (T := T x) (ok := k x) (items := u x) (levels := r x))) := by
  let F := problem D T k u r
  let c := read (fun x => (q x).toList) e (fun x => (F x).sol)
  have hc : HasInput c (fun y => D y.w) := hd.capture
  have hi : HasSol c (fun y => F y.w) (fun y => y.item) := Runs.item _ _ _
  refine decode hd hs
    (fun x => Path.Sweep.output (T := T x) (ok := k x) (items := u x) (levels := r x)) ?_
  exact flowOutput (e := c) (D := fun y => D y.w) (m := fun y => m y.w)
    (T := fun y => T y.w) (k := fun y => k y.w)
    (u := fun y => u y.w) (r := fun y => r y.w) hc (a := fun y => y.item) hi

attribute [local irreducible] Path.Layers.solve

/-- Abstract the equality tests used by the layer table. Under the runtime input order,
the source and the abstract search synthesize different tests for pairs of edges. -/
private theorem bodies_eq {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι}
    {n : ℕ} (T : Schedule X n) (ok : ι → Bool) (items : Finset (Item ι))
    (levels : Finset ℚ) (d : DecidableEq (Node T ok items levels))
    (s : DecidableEq (Finset (Item ι))) :
    let L := layers T ok items levels
    Path.Sweep.bodies T ok items levels =
      (@Path.Layers.solve _ _ _ _ _ _ _ L d s _
        (@Path.Layers.tags _ _ _ _ _ _ _ d L)).elim Instance.skip Path.Sweep.output := by
  exact congrArg₂ (fun d s =>
    let L := layers T ok items levels
    (@Path.Layers.solve _ _ _ _ _ _ _ L d s _
      (@Path.Layers.tags _ _ _ _ _ _ _ d L)).elim Instance.skip Path.Sweep.output)
    (Subsingleton.elim _ d) (Subsingleton.elim _ s)

theorem Timing.bodies (h : Timing e D T) (hk : HasTab e D k)
    (hu : Choices e D u) (hr : Rationals e r) :
    HasAnswer e D (fun x => Path.Sweep.bodies (T x) (k x) (u x) (r x)) := by
  let F := problem D T k u r
  have hf : HasFlow e F := h.flow hk hu hr
  have hs := hf.solve (fun x => layers_floor (T x) (k x) (u x) (r x))
  have he (x : Ω) := bodies_eq (T x) (k x) (u x) (r x) (F x).dec (F x).eq
  simp only [he]
  exact answerOfSolution (T := T) (k := k) (u := u) (r := r)
    (q := fun x => (F x).L.solve (F x).L.tags) h.data hs

theorem Timing.weak (h : Timing e D T) (hk : HasTab e D k) :
    HasAnswer e D (fun x => Path.Sweep.weak (T x) (k x)) :=
  (h.optimize hk).better (h.bodies hk (positions h.data) (widths h.data)) h.data

end Low

end SAP.Runtime
