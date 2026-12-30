/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedOutput

@[expose] public section

/-! The mixed comparison, including the controller sweep and the recursion on ranks, in polynomial bit time. -/
namespace SAP.Runtime
open Cells


open Mixed Mixed.Controls Cells.Levels
open scoped Low
set_option synthInstance.maxSize 1024

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MixedCase} {g : Ω → ℤ}
    {s t : ∀ x, (P x).State} {u : ∀ x, Fin (P x).m}
    {b : ∀ x, (P x).Arc} {f : ∀ x, (P x).Frame}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).Item}
    {d : Ω → Bool} {z : ∀ x, Option (P x).Item}
    {es : ∀ x, List (P x).Arc}
    {r : ∀ x, (P x).Row} {rs : ∀ x, List (P x).Row}

open Quantitative.Cutoff
variable {D : Ω → Source}

def Source.mixed (D : Source) (k a : ℕ) : MixedCase where
  D := D
  m := Fintype.card D.Label
  T := D.schedule
  r := radius D.X k
  nonneg := radius_nonneg D.X k
  small := (radius_small D.X k).le
  a := a

theorem HasInput.mixed (h : HasInput e D) (k : ℕ) {a : Ω → ℕ} (ha : Runs e a) :
    HasMixed e (fun x => (D x).mixed k (a x)) :=
  ⟨h.schedule,h.radius k,ha⟩

theorem HasInput.mixedOutputs (h : HasInput e D) (k : ℕ) :
    HasAnswers e D (fun x => Quantitative.Cutoff.mixedOutputs
      (D x).X k (D x).ids (D x).nodup (D x).all) := by
  let c := read (fun _ => List.range n) e (fun _ i => i)
  have hc : HasInput c (fun u => D u.w) := h.capture
  unfold Quantitative.Cutoff.mixedOutputs
  dsimp only
  apply Scan.mapTo (Runs.const (List.range n)).records
  exact (hc.mixed k Runs.slot).solve

theorem mixed_time (k : ℕ) :
    ∃ f : Input → List Output, Turing.MultiTapeTM.ComputableInPolyTime f code code ∧
      ∀ D : Source, f D.data =
        (Quantitative.Cutoff.mixedOutputs D.X k D.ids D.nodup D.all).map D.answer :=
  HasInput.mixedOutputs (Runs.input Source.data) k

end SAP.Runtime
