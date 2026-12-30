/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostTicket

@[expose] public section

/-! Starting a path chooses a retained edge or a row with the current entrance vertex. -/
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

variable [DecidableEq S]

theorem HasChains.free (h : HasChains e P keep rows)
    (ht : Runs e (fun x => (t x).val)) (hs : Runs e (fun x => (P x).key (s x))) :
    Scan e (fun x => Chains.choices (P x).G (keep x) (rows x) (t x) (.inl (s x)))
      (fun x => (P x).ticket (n x)) := by
  let L := fun x => (P x).G.edges (t x) (s x)
  let d := read L e (fun x => (P x).edge)
  let g := read (fun x => List.finRange (n x)) e (fun _ i => i.val)
  have hc : HasChains g (fun u => P u.w) (fun u => keep u.w) (fun u => rows u.w) := h.capture
  have he := h.clock.edges id (Runs.input e) (t := t) (s := s) ht hs
  have hh := Scan.filter he keep
    (h.keepEdge Cursor.w (r := d) (Runs.input _).fst (a := fun u => u.item) (Runs.item _ _ _))
  apply Scan.append
  · apply Scan.mapTo hh
    exact (Runs.item _ _ _).pair (Runs.const ([],[]))
  · apply Scan.options h.count.finRange
    exact hc.initial (e := g) (s := fun u => s u.w) (j := fun u => u.item) hs.capture (Runs.item _ _ _)

theorem HasChains.choices (h : HasChains e P keep rows)
    (ht : Runs e (fun x => (t x).val)) (hz : Runs e (fun x => (P x).state (rows x) (z x))) :
    Scan e (fun x => Chains.choices (P x).G (keep x) (rows x) (t x) (z x))
      (fun x => (P x).ticket (n x)) := by
  have ha : HasSum e (fun x => (P x).key) (fun x => (P x).tailKey (rows x)) z := hz
  apply ha.byCases (fun x v =>
    (Chains.choices (P x).G (keep x) (rows x) (t x) v).map ((P x).ticket (n x)))
  · let d := read (fun x => (z x).getLeft?.toList) e (fun x => (P x).key)
    have hc : HasChains d (fun u => P u.w) (fun u => keep u.w) (fun u => rows u.w) := h.capture
    exact hc.free (e := d) (t := fun u => t u.w) (s := fun u => u.item) ht.capture (Runs.item _ _ _)
  · let L := fun x => (z x).getRight?.toList
    exact continueChain (P := fun u : Cursor L => P u.w) (rows := fun u => rows u.w)
      (v := fun u => u.item) (Runs.item _ _ _)

end SAP.Runtime
