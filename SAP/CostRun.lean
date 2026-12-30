/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostWindowed
public import SAP.CostChainGraph

@[expose] public section

/-! Read off the original path and credited row indices after solving the padded diagram. -/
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

omit [Code V] in
theorem HasChains.project
    {z : ∀ x, (((P x).chain (keep x) (rows x)).window (B x) (ts x)).Output}
    (h : Runs e (fun x => (((P x).chain (keep x) (rows x)).window (B x) (ts x)).result (z x))) :
    Runs e (fun x => (P x).pick (n x) (Chains.result (rows x) (z x))) := by
  let Q := fun x => (P x).chain (keep x) (rows x)
  have hr : Scan e (fun x => (z x).route) (fun x => (Q x).padded) := h.fst
  have ht : Scan e (fun x => Window.read (z x).route) (fun x => (P x).ticket (n x)) :=
    Scan.options hr (fun _ => Sum.getRight?) (Runs.item _ _ _).snd
  have ha : Scan e (fun x => Chains.original (Window.read (z x).route)) (fun x => (P x).edge) :=
    Scan.mapTo ht (fun _ => Prod.fst) _ (Runs.item _ _ _).fst
  have hj : HasDates e (fun x => Chains.chosen (Window.read (z x).route)) :=
    Scan.options ht (fun _ t => t.2.2) (Runs.item _ _ _).snd.snd
  exact (ha.pair h.snd).pair hj

theorem HasChains.run [DecidableEq S] [DecidableEq F] [DecidableEq V]
    (h : HasChains e P keep rows) (hb : HasBoard e (fun x => (P x).D) B) (ht : HasDates e ts)
    (bounds : ∀ x, (B x).Bounds) (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    HasMaybe e (fun x => (P x).pick (n x))
      (fun x => (P x).A.run (P x).G (keep x) (rows x) (B x) (ts x) (bounds x) η hp hu) := by
  let Q := fun x => (P x).chain (keep x) (rows x)
  let W := fun x => (Q x).window (B x) (ts x)
  have hg := HasClockGraph.window (P := Q) (B := B) h.chain hb ht
  have hm := HasClockGraph.solve (P := W) (B := B) hg hb bounds η hp hu
  let L := fun x => ((W x).A.solve (W x).G (B x) (bounds x) η hp hu).toList
  apply HasMaybe.map hm (fun x => Chains.result (rows x))
  exact HasChains.project (P := fun u : Cursor L => P u.w) (B := fun u => B u.w)
    (keep := fun u => keep u.w) (rows := fun u => rows u.w) (ts := fun u => ts u.w)
    (z := fun u => u.item) (Runs.item _ _ _)

end SAP.Runtime
