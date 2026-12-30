/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeMerge

@[expose] public section

/-! # The finite address menu, permissions and assignment vectors -/
namespace SAP.Runtime
open DSA.Sweep Explicit

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {G : Ω → List ℚ}
    {ok : ∀ x, (D x).Label → ℚ → Bool}

/-- A grid and an algorithm for testing permission. The same test can
be run after binding new jobs and temporary data to the context. -/
structure Gate (e : Ω → R) (D : Ω → Source) (G : Ω → List ℚ)
    (ok : ∀ x, (D x).Label → ℚ → Bool) : Prop where
  data : HasInput e D
  menu : Runs e G
  permit : ∀ {Γ : Type 1} {S : Type} [Code S] (p : Γ → Ω) {r : Γ → S},
    Runs r (fun x => e (p x)) →
    ∀ {i : ∀ x, (D (p x)).Label} {u : Γ → ℚ}, HasJob r (fun x => D (p x)) i →
    Runs r u → Runs r (fun x => ok (p x) (i x) (u x))

theorem Gate.base (h : Gate e D G ok) (p : Γ → Ω) {r : Γ → S}
    (k : Runs r (fun x => e (p x))) :
    Gate r (fun x => D (p x)) (fun x => G (p x)) (fun x => ok (p x)) where
  data := h.data.base (p := p) k
  menu := h.menu.base (p := p) k
  permit q _ hk _ _ hi hu := h.permit (p ∘ q) (k.base (p := q) hk) hi hu

theorem Gate.capture (h : Gate e D G ok) {I : Ω → Type} {l : ∀ x, List (I x)}
    {a : ∀ x, I x → A} :
    Gate (read l e a) (fun u => D u.w) (fun u => G u.w) (fun u => ok u.w) :=
  h.base Cursor.w (Runs.input _).fst

theorem HasJobs.item {l : ∀ x, List (D x).Label} :
    HasJob (read l e (fun x => (D x).job)) (fun u => D u.w) (fun u => u.item) :=
  Runs.item _ _ _

theorem HasJobs.nil : HasJobs e D (fun _ => []) := Runs.const []

theorem HasJobs.cons {l : ∀ x, List (D x).Label} (h : HasJobs e D l)
    {i : ∀ x, (D x).Label} (k : HasJob e D i) :
    HasJobs e D (fun x => i x :: l x) := k.cons h

theorem HasJobs.mem {l : ∀ x, List (D x).Label} (h : HasJobs e D l)
    {i : ∀ x, (D x).Label} (k : HasJob e D i) :
    Runs e (fun x => decide (i x ∈ l x)) :=
  Scan.mem h (fun x => (D x).job_inj) (i := i) k

theorem HasJobs.take {l : ∀ x, List (D x).Label} (h : HasJobs e D l)
    {n : Ω → ℕ} (k : Runs e n) : HasJobs e D (fun x => (l x).take (n x)) :=
  Scan.take h k

theorem HasJobs.drop {l : ∀ x, List (D x).Label} (h : HasJobs e D l)
    {n : Ω → ℕ} (k : Runs e n) : HasJobs e D (fun x => (l x).drop (n x)) :=
  Scan.drop h k

theorem HasJobs.rev {l : ∀ x, List (D x).Label} (h : HasJobs e D l) :
    HasJobs e D (fun x => (l x).reverse) := Scan.reverse h

theorem Runs.addr {n : Ω → ℕ} (h : Runs e G) (k : Runs e n) :
    Runs e (fun x => Explicit.addr (G x) (n x)) :=
  (h.atIndex (k.subN (.const 1))).getD (.const 0)

theorem HasTab.put {v : ∀ x, (D x).Label → ℕ} {i : ∀ x, (D x).Label}
    {n : Ω → ℕ} (h : HasTab e D v) (hd : HasInput e D)
    (k : HasJob e D i) (hn : Runs e n) :
    HasTab e D (fun x => DSA.Sweep.put (v x) (i x) (n x)) := by
  apply hd.tab
  let ctx := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hj : HasJob ctx (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have hi : HasJob ctx (fun u => D u.w) (fun u => i u.w) := k.capture
  have hv : HasTab ctx (fun u => D u.w) (fun u => v u.w) := h.capture
  exact (hj.eq hi).branch hn.capture (hv.apply hj)

theorem HasInput.zeros (h : HasInput e D) :
    HasTab e D (fun _ _ => (0:ℕ)) :=
  h.tab _ (.const 0)

theorem HasJob.pay {i : ∀ x, (D x).Label} (k : HasJob e D i) {n : Ω → ℕ} (hn : Runs e n) :
    Runs e (fun x => Explicit.pay (D x).X (i x) (n x)) :=
  (hn.equal (.const 0)).branch (.const 0) k.profit

theorem HasTab.score {v : ∀ x, (D x).Label → ℕ} (h : HasTab e D v)
    {l : ∀ x, List (D x).Label} (hl : HasJobs e D l) :
    Runs e (fun x => Sweep.score (pay (D x).X) (l x) (v x)) := by
  apply Runs.sum
  apply Scan.map hl
  let ctx := read l e (fun x => (D x).job)
  have hj : HasJob ctx (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have hv : HasTab ctx (fun u => D u.w) (fun u => v u.w) := h.capture
  exact hj.pay (hv.apply hj)

end SAP.Runtime
