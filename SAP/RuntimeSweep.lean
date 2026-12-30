/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeRows

@[expose] public section

/-! # The polynomial-time implementation of the explicit sweep

All rows are retained, so that later stages can use their entries as graph
vertices. The index of the current event is recovered from the row count.
-/
namespace SAP.Runtime
open DSA.Sweep Explicit Turing.MultiTapeTM

namespace Source

variable (D : Source) (G : List ℚ) (ok : D.Label → ℚ → Bool)

def snapshot (order u : List D.Label) :=
  D.trace G ok u.reverse (order.drop u.length)

theorem snapshot_count (order u : List D.Label) :
    (D.snapshot G ok order u).length - 1 = u.length := by
  simp [snapshot,trace_length]

theorem snapshot_step {order u : List D.Label} {i : D.Label} (h : u ++ [i] <+: order) :
    D.snapshot G ok order (u ++ [i]) =
      D.stored G ok (i::u.reverse) (order.drop (u.length+1)) ::
      D.snapshot G ok order u := by
  obtain ⟨suffix,hs⟩ := h
  subst order
  simp only [snapshot,List.reverse_append,List.reverse_singleton,List.singleton_append,trace,
    List.length_append,List.length_singleton]
  rw [← List.length_singleton (a := i),← List.length_append,List.drop_left,
    List.append_assoc,List.drop_left,List.singleton_append]

end Source

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {G : Ω → List ℚ} {ok : ∀ x, (D x).Label → ℚ → Bool}
    {l : ∀ x, List (D x).Label}

theorem Gate.advance (h : Gate e D G ok) (hl : HasJobs e D l) :
    Runs (stepInput l e (fun x => (D x).job) (fun x => (D x).snapshot (G x) (ok x) (l x)))
      (fun t => (D t.w).snapshot (G t.w) (ok t.w) (l t.w) (t.seen ++ [t.item])) := by
  let ctx := stepInput l e (fun x => (D x).job) (fun x => (D x).snapshot (G x) (ok x) (l x))
  let d := fun t : Tick l => D t.w
  have data := Runs.input ctx
  have hg := h.base Tick.w data.fst.fst
  have hi : HasJob ctx d (fun t => t.item) := data.snd
  have hs : HasJobs ctx d (fun t => l t.w) := hl.prior
  have old := data.fst.snd
  have len : Runs ctx (fun t => t.seen.length) :=
    (old.count.subN (.const 1)).congr fun _ => Source.snapshot_count _ _ _ _ _
  have prev : HasJobs ctx d (fun t => t.seen.reverse) := by
    apply (hs.take len).rev.congr
    intro t
    obtain ⟨suffix,he⟩ := t.pre
    dsimp only
    rw [← he,List.take_left]
  have next := hs.drop (len.plus (.const 1))
  have row : HasStates ctx d (fun t => (d t).states (G t.w) (ok t.w) t.seen.reverse
      ((l t.w).drop t.seen.length)) :=
    (old.headD (.const [])).congr fun _ => Source.trace_head _ _ _ _ _
  have new := (hg.steps row hi prev).prune (prev.cons hi) next
  apply (Runs.cons new old).congr
  intro t
  rw [Source.snapshot_step _ _ _ t.before]
  obtain ⟨suffix,he⟩ := t.before
  simp only [ctx,stepInput,d,Source.snapshot,Source.stored,Source.states]
  simp only [Sweep.dp]
  rw [← he,List.append_assoc,List.singleton_append,List.drop_left]
  simp only [List.drop_add_one_eq_tail_drop,List.drop_left,List.tail_cons]

theorem Gate.trace (h : Gate e D G ok) (hl : HasJobs e D l) (q : ℕ)
    (hn : ∀ x, (l x).Nodup)
    (hb : ∀ x, ∀ i ∈ l x, ∀ b, ok x i b → (D x).X.capacity ≤ q * (D x).X.height i) :
    Runs e (fun x => (D x).trace (G x) (ok x) ((D x).X.arrivals (l x)).reverse []) := by
  let order := fun x => (D x).X.arrivals (l x)
  have ho : HasJobs e D order := hl.arrivals
  have nil : Runs e (fun x => (D x).snapshot (G x) (ok x) (order x) []) :=
    h.data.zeros.single.single
  have size : Bound e (fun x => traceSize (l x).length (D x).ids.length (G x).length q) := by
    have n := (Scan.count hl).bound
    have m := h.data.num.bound
    have g := h.menu.count.bound
    have row := ((PolyBounded.const 1).add (n.mul (g.add (.const 1)))).pow q
    have vec := m.mul (((PolyBounded.const 2).mul g).add (.const 1))
    have stored := row.mul (((PolyBounded.const 2).mul vec).add (.const 1))
    exact (n.add (.const 1)).mul (((PolyBounded.const 2).mul stored).add (.const 1))
  refine (Scan.fold ho (fun x => (D x).snapshot (G x) (ok x) (order x)) nil
    (h.advance ho) size ?_).congr ?_
  · intro x u hu
    apply Source.trace_size (hn x) _ (hb x)
    rw [List.reverse_reverse]
    change order x = _
    obtain ⟨suffix,he⟩ := hu
    rw [← he,List.drop_left]
  · intro x
    simp [Source.snapshot,order]

theorem Gate.dp (h : Gate e D G ok) (hl : HasJobs e D l) (q : ℕ)
    (hn : ∀ x, (l x).Nodup)
    (hb : ∀ x, ∀ i ∈ l x, ∀ b, ok x i b → (D x).X.capacity ≤ q * (D x).X.height i) :
    HasStates e D (fun x => (D x).states (G x) (ok x) ((D x).X.arrivals (l x)).reverse []) :=
  ((h.trace hl q hn hb).headD (.const [])).congr fun _ => Source.trace_head _ _ _ _ _

end SAP.Runtime
