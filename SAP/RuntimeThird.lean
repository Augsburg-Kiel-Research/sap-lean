/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeWindows

@[expose] public section

/-! # The entire third comparison algorithm on a binary multitape machine -/
namespace SAP.Runtime
open Quantitative.Cutoff Turing.MultiTapeTM

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {l : ∀ x, List (D x).Label}

theorem HasJobs.third (h : HasJobs e D l) (hd : HasInput e D) (k : ℕ) (g : Limits) :
    HasAnswer e D (fun x => thirdAnswer (D x).X k (l x) g (D x).tag) :=
  HasPlaces.solve (h.places hd k g) hd g.windows g.sides (widthBound k g) g.degree

/-- All menu bounds are constants of the algorithm. The task list,
rational coordinates, profit data and capacity are arbitrary inputs. -/
theorem third_time (k : ℕ) (g : Limits) :
    ∃ f : Input → Output, ComputableInPolyTime f code code ∧
      ∀ D : Source, f D.data = D.answer (thirdAnswer D.X k D.ids g D.tag) :=
  HasJobs.third (HasInput.ids (Runs.input Source.data)) (Runs.input Source.data) k g

theorem third_valid_time (k : ℕ) (g : Limits) :
    ∃ f : Input → Output, ComputableInPolyTime f code code ∧
      ∀ D : Source, ∃ a : Answer D.Label, f D.data = D.answer a ∧ D.X.Valid a ∧
        a = thirdAnswer D.X k D.ids g D.tag := by
  obtain ⟨f,hf,hs⟩ := third_time k g
  exact ⟨f,hf,fun D => ⟨_,hs D,third_valid _ _ _ _ _,rfl⟩⟩

end SAP.Runtime
