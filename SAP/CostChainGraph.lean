/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostChainNext
public import SAP.CostChoices

@[expose] public section

/-! An edge carries its underlying transition, the prescribed suffix and an optional row credit. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
open scoped Low
open Quantitative.Path.Slots
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}

variable {B : ∀ x, Board (P x).D.X (P x).m (P x).k}
    {s : ∀ x, (P x).σ} {a : ∀ x, (P x).Arc} {i : ∀ x, (P x).D.Label}
    {j : ∀ x, Label (P x).D.Label (P x).m}

variable {n : Ω → ℕ} {rows : ∀ x, Fin (n x) → Chains.Row (P x).σ (P x).E}
    {keep : ∀ x, (P x).E → Bool} {ts : ∀ x, List (Fin (P x).m)}

variable {t : ∀ x, Fin (P x).m} {z : ∀ x, Chains.State (rows x)}
    {w : ∀ x, Chains.Ticket (P x).E (n x)}

theorem HasChains.edges [DecidableEq S] (h : HasChains e P keep rows)
    (ht : Runs e (fun x => (t x).val)) (hz : Runs e (fun x => (P x).state (rows x) (z x))) :
    Scan e (fun x => ((P x).chain (keep x) (rows x)).G.edges (t x) (z x))
      (fun x => (P x).ticket (n x)) := by
  let L := fun x => Chains.choices (P x).G (keep x) (rows x) (t x) (z x)
  let d := read L e (fun x => (P x).ticket (n x))
  have hm := (h.clock.info Cursor.w (r := d) (Runs.input _).fst
    (a := fun u => u.item.1) (Runs.item _ _ _).fst).2.2.1
  apply Scan.filter (h.choices (t := t) (z := z) ht hz)
    (fun x a => decide ((P x).G.time a.1 = t x))
  apply (hm.equal ht.capture).congr
  intro u
  simp [Fin.ext_iff]

theorem HasChains.chain [DecidableEq S] [DecidableEq F] (h : HasChains e P keep rows) :
    HasClockGraph e (fun x => (P x).chain (keep x) (rows x)) where
  start := h.clock.start.single.pair (.const [])
  vertices := h.vertices
  accept p _ q v hv := (h.base p q).accept (z := v) hv
  edges p _ q t v ht hv := (h.base p q).edges (P := fun x => P (p x)) (rows := fun x => rows (p x)) (t := t) (z := v) ht hv
  info p _ q a ha := by
    have hc := h.base p q
    obtain ⟨_,hr,ht,ho,hv⟩ := h.clock.info p q (a := fun x => (a x).1) ha.fst
    exact ⟨hc.dest (w := a) ha,hr.add (hc.bonus (w := a) ha),ht,ho,hv⟩
  allow p _ q i hi := h.clock.allow p q (i := i) hi
  states := h.clock.states
  permits p _ q i v hi hv := h.clock.permits p q (i := i) (v := v) hi hv

end SAP.Runtime
