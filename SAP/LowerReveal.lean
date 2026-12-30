/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerMarginal

@[expose] public section

/-! # Resampling identities for a column and a single row -/

namespace SAP.Lower
open Sampler Function
noncomputable section

theorem avg.update_coord {A L : Type} [Fintype L] [DecidableEq L] [Fintype A] [Nonempty A]
    (i : L) (g : (L → A) → ℝ) :
    (avg fun x => avg fun a => g (update x i a)) = avg g := by
  let e := Equiv.piSplitAt i (fun _ => A)
  have he : ∀ p : A × ({j : L // j ≠ i} → A), ∀ b,
      update (e.symm p) i b = e.symm (b,p.2) := by
    intro p b
    ext j
    by_cases h : j = i
    · subst j; simp [e,Equiv.piSplitAt_symm_apply]
    · simp [e,Equiv.piSplitAt_symm_apply,h,update_of_ne]
  conv_lhs => rw [←avg.equiv e.symm,avg.prod]
  conv_rhs => rw [←avg.equiv e.symm,avg.prod]
  simp only [he,avg.const]
  rw [avg.swap]

namespace Cube

theorem atom_expect (j : Fin 4) (g : Bool → ℝ) :
    (avg fun z => g (atomBit z j)) = 2/7*g true + 5/7*g false := by
  have he : ∀ z, g (atomBit z j) =
      ∑ b, g b * (if atomBit z j = b then 1 else 0) := by
    intro z; simp
  simp only [he,avg.sum,avg.mul,atom_law]
  norm_num [Fintype.sum_bool,law]
  ring

variable {L : Type} [Fintype L] [DecidableEq L]

omit [Fintype L] in
theorem input_update (z : L → Atom) (i : L) (a : Atom) (j : Fin 4) :
    input (update z i a) j = update (input z j) i (atomBit a j) := by
  ext l
  by_cases h : l = i
  · subst l; simp [input,atomBit]
  · simp [input,h,update_of_ne]

theorem expect_axis (i : L) (g : Cube L → ℝ) :
    (expect fun y => 2/7*g (update y i true) + 5/7*g (update y i false)) = expect g := by
  rw [←row_expect 0,←row_expect 0 g]
  conv_rhs => rw [←avg.update_coord i]
  refine avg.congr fun z => ?_
  simp only [input_update]
  exact (atom_expect 0 (fun b => g (update (input z 0) i b))).symm

end Cube
end
end SAP.Lower
