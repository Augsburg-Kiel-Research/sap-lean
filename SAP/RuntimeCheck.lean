/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeGate

@[expose] public section

/-! # Legality tests, frontier keys and sweep transitions -/
namespace SAP.Runtime
open DSA.Sweep Explicit
variable {Ω : Type 1} {R : Type} [Code R]
    {e : Ω → R} {D : Ω → Source} {G : Ω → List ℚ}
    {ok : ∀ x, (D x).Label → ℚ → Bool}
    {v : ∀ x, (D x).Label → ℕ} {l m : ∀ x, List (D x).Label}
    {i j : ∀ x, (D x).Label}

theorem Gate.single (h : Gate e D G ok) (hv : HasTab e D v) (hi : HasJob e D i) :
    Runs e (fun x => decide (v x (i x) ≤ (G x).length ∧ (v x (i x) ≠ 0 →
      ok x (i x) (addr (G x) (v x (i x))) ∧ 0 ≤ addr (G x) (v x (i x)) ∧
      addr (G x) (v x (i x)) + (D x).X.height (i x) ≤ (D x).X.capacity))) := by
  have n := hv.apply hi
  have b := h.menu.addr n
  have p := h.permit id (Runs.input e) hi b
  exact (n.leN h.menu.count).conj ((n.equal (.const 0)).compl.imp
    (p.test.conj (((Runs.const 0).le b).conj ((b.add hi.height).le h.data.capacity))))

theorem Gate.pair (h : Gate e D G ok) (hv : HasTab e D v)
    (hi : HasJob e D i) (hj : HasJob e D j) :
    Runs e (fun x => decide (i x ≠ j x → (D x).X.Meet (i x) (j x) →
      v x (i x) ≠ 0 → v x (j x) ≠ 0 →
      addr (G x) (v x (i x)) + (D x).X.height (i x) ≤ addr (G x) (v x (j x)) ∨
      addr (G x) (v x (j x)) + (D x).X.height (j x) ≤ addr (G x) (v x (i x)))) := by
  have a := hv.apply hi
  have b := hv.apply hj
  have u := h.menu.addr a
  have w := h.menu.addr b
  exact (hi.eq hj).compl.imp ((hi.meet hj).imp ((a.equal (.const 0)).compl.imp
    ((b.equal (.const 0)).compl.imp
      (((u.add hi.height).le w).disj ((w.add hj.height).le u)))))

attribute [local instance 2000] List.decidableBAll

theorem Gate.check (h : Gate e D G ok) (hv : HasTab e D v) (hl : HasJobs e D l) :
    Runs e (fun x => Explicit.check (D x).X (G x) (ok x) (l x) (v x)) := by
  unfold Explicit.check Good
  let ctx := read l e (fun x => (D x).job)
  let d := fun u : Cursor l => D u.w
  have hi : HasJob ctx d (fun u => u.item) := HasJobs.item
  have hs : HasJobs ctx d (fun u => l u.w) := hl.capture
  have hg : Gate ctx d (fun u => G u.w) (fun u => ok u.w) := h.capture
  have ht : HasTab ctx d (fun u => v u.w) := hv.capture
  refine Runs.conj ?_ ?_
  · refine Scan.forallMem hl _ ?_
    exact hg.single ht hi
  · refine Scan.forallMem hl _ ?_
    refine Scan.forallMem hs _ ?_
    exact hg.capture.pair ht.capture hi.capture HasJobs.item

theorem HasJobs.frontier (hl : HasJobs e D l) (hm : HasJobs e D m) :
    HasJobs e D (fun x => DSA.Sweep.frontier (touches (D x).X.Meet) (l x) (m x)) := by
  unfold DSA.Sweep.frontier
  apply Scan.filter hl
  let ctx := read l e (fun x => (D x).job)
  let d := fun u : Cursor l => D u.w
  have hi : HasJob ctx d (fun u => u.item) := HasJobs.item
  have hs : HasJobs ctx d (fun u => m u.w) := hm.capture
  apply Scan.any hs
  let ctx' := read (fun u : Cursor l => m u.w) ctx (fun u => (d u).job)
  have hj : HasJob ctx' (fun u => d u.w) (fun u => u.item) := HasJobs.item
  have hk : HasJob ctx' (fun u => d u.w) (fun u => u.w.item) := hi.capture
  exact (hk.meet hj).disj (hj.meet hk)

theorem HasTab.key (hv : HasTab e D v) (hl : HasJobs e D l) (hm : HasJobs e D m) :
    Runs e (fun x => DSA.Sweep.key (touches (D x).X.Meet) (l x) (m x) (v x)) := by
  apply Scan.map (hl.frontier hm)
  exact HasTab.apply hv.capture HasJobs.item

abbrev HasStates (e : Ω → R) (D : Ω → Source)
    (xs : ∀ x, List ((D x).Label → ℕ)) :=
  Scan e xs (fun x => (D x).tab (A := ℕ))

theorem Gate.choices (h : Gate e D G ok) (hv : HasTab e D v) (hi : HasJob e D i) :
    HasStates e D (fun x => (List.range ((G x).length+1)).map (put (v x) (i x))) := by
  apply Scan.mapTo (h.menu.count.plus (.const 1)).range.records
  exact HasTab.put hv.capture h.data.capture hi.capture Runs.slot

theorem Gate.steps (h : Gate e D G ok)
    {xs : ∀ x, List ((D x).Label → ℕ)} (hs : HasStates e D xs)
    (hi : HasJob e D i) (hl : HasJobs e D l) :
    HasStates e D (fun x => DSA.Sweep.steps (Explicit.check (D x).X (G x) (ok x))
      (G x).length (i x) (l x) (xs x)) := by
  unfold DSA.Sweep.steps
  apply Scan.bind hs
  let ctx := read xs e (fun x => (D x).tab (A := ℕ))
  let d := fun u : Cursor xs => D u.w
  have hg : Gate ctx d (fun u => G u.w) (fun u => ok u.w) := h.capture
  have hv : HasTab ctx d (fun u => u.item) := Runs.item _ _ _
  have hj : HasJob ctx d (fun u => i u.w) := hi.capture
  have hk : HasJobs ctx d (fun u => i u.w :: l u.w) := (hl.cons hi).capture
  apply Scan.filter (hg.choices hv hj)
  exact hg.capture.check (Runs.item _ _ _) hk.capture

theorem HasStates.prune {xs : ∀ x, List ((D x).Label → ℕ)} (hs : HasStates e D xs)
    (hl : HasJobs e D l) (hm : HasJobs e D m) :
    HasStates e D (fun x => DSA.Sweep.merge
      (DSA.Sweep.key (touches (D x).X.Meet) (l x) (m x))
      (Sweep.sort (Sweep.score (pay (D x).X) (l x)) (xs x))) := by
  have ht : HasStates e D (fun x => Sweep.sort (Sweep.score (pay (D x).X) (l x)) (xs x)) := by
    apply Scan.sort hs
    exact HasTab.score (Runs.item _ _ _) hl.capture
  apply Scan.merge ht
  exact HasTab.key (Runs.item _ _ _) hl.capture hm.capture

end SAP.Runtime
