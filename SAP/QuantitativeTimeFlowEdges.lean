/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowNext
public import SAP.QuantitativeTimeOptimize

@[expose] public section

/-! Encoding the edge-labelled layers of the unknown-row search. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Cells
variable {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {s : ∀ x, Finset (D x).Label} {p : ∀ x, Uniform.Slot (D x).X.capacity}
open Path.Sweep
set_option synthInstance.maxSize 8192
attribute [local instance 2100] Finset.decidableDforallFinset
attribute [local instance] Path.Board.choiceOrder
variable {v w : ∀ x, Edge (D x).Label}
    {V : ∀ x, Finset (Edge (D x).Label)} {k : ∀ x, (D x).Label → Bool}
    {u : ∀ x, Finset (Choice (D x))} {r : Ω → Finset ℚ}
set_option maxHeartbeats 600000

private theorem sort_attach {I : Type} [LinearOrder I] (s : Finset I) :
    (s.attach.sort (· ≤ ·)).map Subtype.val = s.sort (· ≤ ·) := by
  let f : {i // i ∈ s} ↪ I := Function.Embedding.subtype _
  have he : s.attach.map f = s := by ext; simp [f]
  have h := Finset.map_sort f s.attach (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)
  rw [he] at h
  exact h

theorem sentinel (h : HasInput e D) :
    Runs e (fun x => Path.Sweep.sentinel (D x).X) := by
  have hh : HasSet e (fun _ => Function.Embedding.refl ℤ)
      (fun x => univ.image fun i => Tiny.level ((D x).X.height i)) :=
    HasSet.image (allJobs h) _ Jobs.item.height.level
  exact (sortInts e).minimum (HasSet.insert hh h.capacity.level) (fun _ => insert_nonempty _ _)

theorem HasEdge.tag (h : HasEdge e D v) (hd : HasInput e D) :
    Runs e (fun x => Path.Sweep.tag (D x).X (Path.Sweep.level (v x))) :=
  ((Runs.const 0).lt h.level).branch h.level.level (sentinel hd)

abbrev flow {D : Source} {m : ℕ} (T : Schedule D.X m) (k : D.Label → Bool)
    (u : Finset (Choice D)) (r : Finset ℚ) : Flow EdgeCode where
  D := D
  m := m
  T := T
  E := Node T k u r
  σ := Finset (Choice D)
  key := (Function.Embedding.subtype _).trans (vector D)
  L := layers T k u r

theorem Timing.flow (h : Timing e D T) (hk : HasTab e D k)
    (hu : Choices e D u) (hr : Rationals e r) :
    HasFlow e (fun x => Low.flow (D := D x) (T x) (k x) (u x) (r x)) := by
  refine ⟨h.standard,?_,hk,?_,?_⟩
  · apply ((sortEdges D e).sorted (h.edges hk hu hr)).congr
    intro x
    let V := Path.Sweep.edges (T x) (k x) (u x) (r x)
    change (V.sort (· ≤ ·)).map (vector (D x)) =
      (V.attach.sort (· ≤ ·)).map (⇑(vector (D x)) ∘ Subtype.val)
    rw [← List.map_map,sort_attach]
  · intro Γ B _ q z hz i hi
    have hc := h.pull q hz
    have he : HasEdge z (fun y => D (q y)) (fun y => (i y).val) := hi
    exact ⟨he.time,he.tag hc.data,he.reward hc⟩
  · intro Γ B _ q z hz i j hi hj
    have hc := h.pull q hz
    have hm : HasEdge z (fun y => D (q y)) (fun y => (i y).val) := hi
    have hn : HasEdge z (fun y => D (q y)) (fun y => (j y).val) := hj
    exact HasSet.eq (hm.dst hc) (hn.src hc)

end Low

end SAP.Runtime
