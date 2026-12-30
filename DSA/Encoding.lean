/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TrialCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat

@[expose] public section

/-!
# Binary inputs and outputs

The tape starts with an accuracy, followed by a list of triples in input
order. A rational is encoded by a signed binary numerator and a positive
binary denominator in lowest terms. The output is one rational bottom per
input position. No optimum or comparison certificate is encoded.
-/
namespace DSA.Machine

open Turing.MultiTapeTM
open Cslib.Encoding (encList length_le_length_encList)

abbrev Row := ℚ × ℚ × ℚ
abbrev Data := ℚ × List Row

def rowCode : Row ↪ Tape := encProd encRat (encProd encRat encRat)
def dataCode : Data ↪ Tape := encProd encRat (encList rowCode)
def outputCode : List ℚ ↪ Tape := encList encRat

variable {n : ℕ}

def rows (X : Instance (Fin n)) : List Row :=
  List.ofFn fun i => (X.start i, X.stop i, X.height i)

def input (ε : ℚ) (X : Instance (Fin n)) := dataCode (ε, rows X)
def output (y : Fin n → ℚ) := outputCode (List.ofFn y)

theorem input_size (ε : ℚ) (X : Instance (Fin n)) : n ≤ (input ε X).length := by
  have h := length_le_length_encList rowCode (rows X)
  rw [show (rows X).length = n by simp [rows]] at h
  exact h.trans (length_le_encProd_right encRat (encList rowCode) (ε, rows X))

theorem input_injective {X Y : Instance (Fin n)} {ε δ : ℚ} (h : input ε X = input δ Y) :
    ε = δ ∧ X = Y := by
  obtain ⟨he,hx⟩ := Prod.mk.inj (dataCode.injective h)
  have heq := List.ofFn_injective hx
  obtain ⟨s,t,v,hv,hp⟩ := X
  obtain ⟨s',t',v',hv',hp'⟩ := Y
  have hs : s = s' := funext fun i => congrArg Prod.fst (congrFun heq i)
  have ht : t = t' := funext fun i => congrArg (fun r : Row => r.2.1) (congrFun heq i)
  have hh : v = v' := funext fun i => congrArg (fun r : Row => r.2.2) (congrFun heq i)
  subst s' t' v'
  exact ⟨he,rfl⟩

theorem output_injective {y z : Fin n → ℚ} (h : output y = output z) : y = z :=
  List.ofFn_injective (outputCode.injective h)

/-- The parameter used to state a running time on all tapes. A string
outside the input encoding receives the default parameter one. -/
noncomputable def parameter (w : Tape) : ℕ := by
  classical
  exact if h : ∃ p, dataCode p = w then Rounding.accuracy h.choose.1 else 1

theorem parameter_data (p : Data) : parameter (dataCode p) = Rounding.accuracy p.1 := by
  have h : ∃ q, dataCode q = dataCode p := ⟨p,rfl⟩
  unfold parameter
  rw [dite_eq_left h, dataCode.injective h.choose_spec]

theorem parameter_input (ε : ℚ) (X : Instance (Fin n)) :
    parameter (input ε X) = Rounding.accuracy ε := parameter_data _

/-- Output semantics of the unrestricted theorem. In the integral case
the very same output addresses must be integers. -/
def Correct (f : Tape → Tape) : Prop :=
  ∀ (k : ℕ) (X : Instance (Fin k)) (ε : ℚ), 0 < ε → ε ≤ 1 →
    ∃ (y : Fin k → ℚ) (H : ℚ), f (input ε X) = output y ∧
      X.Approx (1 + ε) (fun i => (y i : ℝ)) H ∧
      ((∃ h, X.Integral h) → ∀ i, ∃ b : ℕ, y i = b)

/-- Statement of the machine goal. -/
def Unrestricted : Prop := ∃ f, Correct f ∧ EPTASCost parameter f

end DSA.Machine
