/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePositionBundles
public import SAP.CellsPositionEntry

@[expose] public section

/-! Restoring direct reservations at the bent coordinates and retaining fractional cell addresses. -/
namespace SAP.Runtime
open Cells


open Position

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {H : ∀ x, Tiny.Layer.Table (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}
    {j : ∀ x, Layer.Mark (D x).Label} {js : ∀ x, List (Layer.Mark (D x).Label)}
    {v w : ∀ x, Option (Layer.Mark (D x).Label)}
    {V : Ω → Plan} {p : Ω → Place} {U : Ω → Span}

variable {b : ∀ x, Layer.Output (D x).Label (r x) (a x) (g x)}

theorem HasSpan.addr (h : HasSpan e U) (hv : HasPlan e V)
    {C : Ω → ℚ} (hc : Runs e C) :
    Runs e (fun x => if (V x).edge then C x-(V x).bend (Position.grid.right (U x).2)
      else (V x).bend (Position.grid.left (U x).1)) := by
  exact hv.edge.test.branch (hc.sub (hv.bend (h.upper hv).right)) (hv.bend (h.lower hv).left)

theorem HasPlan.addr (h : HasPlan e V) (hd : HasInput e D)
    (ht : HasMaybe e (fun _ => spanCode) (fun x => (b x).bundle (i x)))
    (ha : Runs e (fun x => (b x).addr (i x))) :
    Runs e (fun x => Layer.addr (V x) (D x).X (b x) (i x)) := by
  let c := read (fun x => ((b x).bundle (i x)).toList) e (fun _ => spanCode)
  have hs : HasSpan c (fun u => u.item) := Runs.item _ _ _
  apply (HasMaybe.elim ht ha (fun x u => if (V x).edge then
    (D x).X.capacity-(V x).bend (Position.grid.right u.2)
    else (V x).bend (Position.grid.left u.1)) (hs.addr h.capture hd.capacity.capture)).congr
  intro x
  unfold Layer.addr
  cases (b x).bundle (i x) <;> rfl

theorem HasPlan.read (h : HasPlan e V) (hd : HasInput e D)
    (ht : HasTab e D (fun x i => singletonKey spanCode ((b x).bundle i)))
    (ha : HasAnswer e D (fun x => ⟨assigned (b x).cell,(b x).addr⟩)) :
    HasAnswer e D (fun x => ⟨Layer.occupied (b x),Layer.addr (V x) (D x).X (b x)⟩) := by
  let c := Runtime.read (fun x => (D x).ids) e (fun x => (D x).job)
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have hp : HasPlan c (fun u => V u.w) := h.capture
  have hh : HasAnswer c (fun u => D u.w) (fun u => ⟨assigned (b u.w).cell,(b u.w).addr⟩) :=
    ha.capture
  have hr : HasTab c (fun u => D u.w) (fun u i => singletonKey spanCode ((b u.w).bundle i)) :=
    ht.capture
  have hs : HasMaybe c (fun _ => spanCode) (fun u => (b u.w).bundle u.item) := hr.apply hi
  unfold HasAnswer Source.answer
  apply hd.tab
  apply Runs.pair
  · apply (((Scan.count hs).equal (.const 0)).compl.disj (hh.mark hi)).congr
    intro u
    apply Bool.eq_iff_iff.mpr
    simp [Layer.occupied,assigned]
    cases (b u.w).bundle u.item <;> simp
  · exact hp.addr (b := fun u => b u.w) (i := fun u => u.item) hd.capture hs (hh.addr hi)

end SAP.Runtime
