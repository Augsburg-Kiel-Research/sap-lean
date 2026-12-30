/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeInput
public import SAP.LowerTapeApprox

@[expose] public section

/-! # A common specification for approximation and hardness

The input gives the capacity followed by the rational task records. The
machine returns one selection bit and one rational address per record.
Only the addresses of selected tasks are used in the packing. -/
namespace SAP
open SAP.Runtime Turing.MultiTapeTM

/-- The order of the input list supplies the task identifiers. One machine
works for every finite instance and every ordering of its tasks. -/
def PolynomialApprox (ρ : ℝ) : Prop :=
  ∃ f : Input → Output, ComputableInPolyTime f code code ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Instance ι) (ids : List ι),
      ids.Nodup → (∀ i, i ∈ ids) →
      ∃ (s : Finset ι) (y : ι → ℚ),
        f (X.capacity, ids.map fun i => (X.start i, X.stop i, X.height i, X.profit i)) =
          ids.map (fun i => (decide (i ∈ s), y i)) ∧
        X.Fits s (fun i => (y i : ℝ)) ∧
        ∀ t, X.Feasible t → (X.value t : ℝ) ≤ ρ * X.value s

theorem PolynomialApprox.of_machine {r : ℚ} (a : ∀ D : Source, Answer D.Label)
    (ht : Runs Source.data (fun D => D.answer (a D)))
    (ha : ∀ D : Source, D.X.Approx r (a D).tasks (a D).addr) :
    PolynomialApprox (r : ℝ) := by
  obtain ⟨f,hf,he⟩ := ht
  refine ⟨f,hf,?_⟩
  intro ι fi dec X ids hn all
  let D : Source := ⟨ι,X,ids,hn,all⟩
  refine ⟨(a D).tasks,(a D).addr,he D,(ha D).1,?_⟩
  intro t h
  exact (Rat.cast_le.mpr ((ha D).2 t h)).trans_eq (Rat.cast_mul _ _)

/-- Forget the addresses and restrict the same algorithm to the integer
instances of the hardness reduction. The two input encodings agree
definitionally. -/
theorem PolynomialApprox.mask {ρ : ℝ} (h : PolynomialApprox ρ) :
    ∃ g : Lower.Tape.Output → List Bool,
      Lower.Tape.ApproxMask ρ g ∧ ComputableInPolyTime g Lower.Tape.outputCode (encList encBool) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨fun u => (f u).map Prod.fst,?_,
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encBool encRat)).comp hf⟩
  intro ι fi dec X ids _ hn all
  obtain ⟨s,y,hs,hy,hv⟩ := he ι X ids hn all
  refine ⟨s,?_,⟨_,hy⟩,hv⟩
  exact (congrArg (List.map Prod.fst) hs).trans List.map_map

end SAP
