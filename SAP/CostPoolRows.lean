/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostChainKeys

@[expose] public section

/-! Enumerate all suffixes of all credited paths, including the empty suffix. -/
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

theorem Runs.suffixes {l : Ω → List F} (h : Runs e l) : Runs e (fun x => (l x).tails) := by
  apply ((h.count.plus (.const 1)).range.select (fun x i => (l x).drop i)
    (h.capture.drop Runs.slot)).congr
  intro x
  apply List.ext_getElem (by simp)
  intro j hj hk
  simp [List.getElem_tails]

theorem HasChains.pool (h : HasChains e P keep rows) :
    Scan e (fun x => Chains.pool (rows x)) (fun x => (P x).stepsKey) := by
  let d := read (fun x => List.finRange (n x)) e (fun _ i => i.val)
  have hc : HasChains d (fun u => P u.w) (fun u => keep u.w) (fun u => rows u.w) := h.capture
  have hh := hc.line (j := fun u => u.item) (Runs.item _ _ _)
  apply Scan.bind h.count.finRange (fun x j => (rows x j).steps.tails)
  apply hh.snd.fst.suffixes.congr
  intro u
  exact List.map_tails _

theorem HasChains.vertices (h : HasChains e P keep rows) :
    Scan e (fun x => ((P x).chain (keep x) (rows x)).G.vertices)
      (fun x => (P x).state (rows x)) := by
  have ht : Scan e (fun x => (Chains.pool (rows x)).attach) (fun x => (P x).tailKey (rows x)) := by
    apply h.pool.congr
    intro x
    change _ = (Chains.pool (rows x)).attach.map (fun v => (P x).stepsKey v.val)
    exact List.attach_map_val.symm
  apply Scan.append
  · apply Scan.mapTo h.clock.vertices
    exact (Runs.item _ _ _).single.pair (.const [])
  · apply Scan.mapTo ht
    exact (Runs.const []).pair (Runs.item _ _ _).single

end SAP.Runtime
