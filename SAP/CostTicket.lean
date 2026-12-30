/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostChainKeys

@[expose] public section

/-! The first ticket records a row number. Later tickets record only the remaining edges. -/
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

variable {w : ∀ x, List (P x).E} {j : ∀ x, Fin (n x)} {z : ∀ x, Option (Fin (n x))}

omit [Code S] [Code V] in
theorem issueFirst (hw : Scan e w (fun x => (P x).edge))
    (hz : HasMaybe e (fun x => tickKey (n x)) z) :
    HasMaybe e (fun x => (P x).ticket (n x)) (fun x => (Chains.emit (w x) (z x)).head?) := by
  apply ((hw.take (Runs.const 1)).select (fun x a => (a,((w x).map (P x).edge).tail,
    (z x).toList.map Fin.val)) (Runs.slot.pair ((Runs.tail hw).capture.pair hz.capture))).congr
  intro x
  dsimp only
  cases w x <;> rfl

theorem HasChains.initial [DecidableEq S] (h : HasChains e P keep rows)
    (hs : Runs e (fun x => (P x).key (s x))) (hj : Runs e (fun x => (j x).val)) :
    HasMaybe e (fun x => (P x).ticket (n x)) (fun x => Chains.initial (rows x) (s x) (j x)) := by
  have hh := h.line (j := j) hj
  have ht := issueFirst (P := P) (w := fun x => (rows x (j x)).steps)
    (z := fun x => some (j x)) hh.snd.fst hj.single
  apply ((hs.equal hh.fst).branch ht (Runs.const [])).congr
  intro x
  by_cases he : s x = (rows x (j x)).enter
  · simp only [ClockGraph.line,he,Chains.initial,ite_true]
  · simp [ClockGraph.line,Chains.initial,he]

omit [Code S] [Code V] in
theorem continueChain {v : ∀ x, {es : List (P x).E // es ∈ Chains.pool (rows x)}}
    (hv : Runs e (fun x => (P x).tailKey (rows x) (v x))) :
    Scan e (fun x => Chains.continuing (rows x) (v x)) (fun x => (P x).ticket (n x)) := by
  apply (issueFirst (P := P) (w := fun x => (v x).val) (z := fun x => (none : Option (Fin (n x))))
    hv (.const [])).congr
  intro x
  dsimp only
  obtain ⟨_ | ⟨_,_⟩,_⟩ := v x <;> rfl

end SAP.Runtime
