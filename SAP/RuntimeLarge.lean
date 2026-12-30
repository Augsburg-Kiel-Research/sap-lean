/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeAnswer

@[expose] public section

/-! # Exact binary polynomial-time algorithm for large tasks -/
namespace SAP.Runtime
open Explicit Turing.MultiTapeTM

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {G : Ω → List ℚ} {ok : ∀ x, (D x).Label → ℚ → Bool}
    {l : ∀ x, List (D x).Label}

theorem Gate.decode (h : Gate e D G ok) (hl : HasJobs e D l)
    {v : ∀ x, (D x).Label → ℕ} (hv : HasTab e D v) :
    HasAnswer e D (fun x => Explicit.decode (G x) (l x) (v x)) := by
  let ctx := read (fun x => (D x).ids) e (fun x => (D x).job)
  let d := fun u : Cursor (fun x => (D x).ids) => D u.w
  have hi : HasJob ctx d (fun u => u.item) := HasJobs.item
  have hs : HasJobs ctx d (fun u => l u.w) := hl.capture
  have ht : HasTab ctx d (fun u => v u.w) := hv.capture
  have hn := ht.apply hi
  unfold HasAnswer Source.answer
  apply h.data.tab
  apply Runs.pair
  · apply ((hs.mem hi).conj (hn.equal (.const 0)).compl).congr
    intro u
    simp [selected]
  · exact h.menu.capture.addr hn

theorem Gate.run (h : Gate e D G ok) (hl : HasJobs e D l) (q : ℕ)
    (hn : ∀ x, (l x).Nodup)
    (hb : ∀ x, ∀ i ∈ l x, ∀ b, ok x i b → (D x).X.capacity ≤ q * (D x).X.height i) :
    HasAnswer e D (fun x => Explicit.run (D x).X (G x) (ok x) (l x)) := by
  unfold Explicit.run
  dsimp only
  apply HasAnswers.best _ h.data
  apply Scan.mapTo (h.dp hl q hn hb)
  exact h.capture.decode hl.arrivals.rev.capture (Runs.item _ _ _)

theorem Runs.grid {B H : Ω → List ℚ} (h : Runs e B) (k : Runs e H) (q : ℕ) :
    Runs e (fun x => Explicit.grid (B x) (H x) q) := by
  induction q with
  | zero => exact h
  | succ q ih =>
    simp only [Explicit.grid]
    apply ih.selectMany
    apply Runs.cons Runs.slot
    apply Runs.select k.capture
    exact Runs.slot.capture.add Runs.slot

theorem HasInput.largeGrid (h : HasInput e D) (hl : HasJobs e D l) (q : ℕ) :
    Runs e (fun x => positions (D x).X q (l x)) := by
  unfold positions heights
  apply Runs.grid (.const [0])
  apply Scan.map _ _ HasJobs.item.height
  apply Scan.filter hl
  exact h.capacity.capture.le ((Runs.const (q : ℚ)).mul HasJobs.item.height)

theorem HasInput.large (h : HasInput e D) (hl : HasJobs e D l)
    (hn : ∀ x, (l x).Nodup) (q : ℕ) :
    HasAnswer e D (fun x => Explicit.large (D x).X q (l x)) := by
  have gate : Gate e D (fun x => positions (D x).X q (l x)) (fun x => big (D x).X q) := by
    refine ⟨h,h.largeGrid hl q,?_⟩
    intro Γ S _ p r hr i b hi _
    exact (h.capacity.base (p := p) hr).le ((Runs.const (q : ℚ)).mul hi.height)
  exact gate.run hl q hn (fun _ _ _ _ h => of_decide_eq_true h)

/-- The machine reads the capacity and a list of rational quadruples.
Its output contains a Boolean and a rational bottom per input position.
On arbitrary instances it maximizes profit among all packings using
only tasks of height at least the capacity divided by the fixed count. -/
theorem large_time (q : ℕ) :
    ∃ f : Input → Output, ComputableInPolyTime f code code ∧
      ∀ D : Source, f D.data = D.answer (Explicit.large D.X q D.ids) :=
  HasInput.large (Runs.input Source.data) (HasInput.ids (Runs.input Source.data))
    Source.nodup q

/-- For every fixed reciprocal height bound the optimum, including its
rational addresses, can be computed in deterministic polynomial time. -/
theorem large_optimal_time (q : ℕ) :
    ∃ f : Input → Output, ComputableInPolyTime f code code ∧
      ∀ D : Source, (∀ i, D.X.capacity ≤ q * D.X.height i) →
        ∃ a : Answer D.Label, f D.data = D.answer a ∧ D.X.Optimal a := by
  obtain ⟨f,hf,hs⟩ := large_time q
  exact ⟨f,hf,fun D h => ⟨_,hs D,large_optimal D.X q D.nodup D.all h⟩⟩

end SAP.Runtime
