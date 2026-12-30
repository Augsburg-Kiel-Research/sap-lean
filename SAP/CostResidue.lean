/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostSigned

@[expose] public section

namespace SAP.Runtime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}

namespace Runs
variable {a : Ω → ℤ} {n : Ω → ℕ}

theorem modZ (h : Runs e a) (k : Runs e n) : Runs e (fun x => a x % (n x:ℤ)) := by
  let r := h.minusPart.modN k
  apply ((h.signedPair.fst.test).branch
    ((r.equal (.const 0)).branch (.const 0) (k.fromParts r))
    (h.toNat.modN k).intCast).congr
  intro x
  simp only [signed,decide_eq_true_eq]
  split
  next hx =>
    let u := (-a x).toNat
    have eq : a x = -(u:ℤ) := by unfold u; omega
    change (if u % n x = 0 then (0:ℤ) else n x - (↑(u % n x):ℤ)) = _
    conv => rhs; rw [eq,Int.neg_emod]
    simp only [← Int.natCast_emod,Int.natAbs_natCast,Int.natCast_dvd_natCast,
      Nat.dvd_iff_mod_eq_zero]
  · rw [Int.natCast_emod,show ((a x).toNat:ℤ) = a x by omega]

theorem divZ (h : Runs e a) (k : Runs e n) (hk : ∀ x, 0 < n x) :
    Runs e (fun x => a x / (n x:ℤ)) := by
  apply (h.signedPair.fst.test.branch
    ((h.minusPart.divN k).intCast.minusZ.subZ
      (((h.minusPart.modN k).equal (.const 0)).branch (.const 0) (.const 1)))
    (h.toNat.divN k).intCast).congr
  intro x
  simp only [signed,decide_eq_true_eq]
  split
  next hx =>
    let u := (-a x).toNat
    have eq : a x = -(u:ℤ) := by unfold u; omega
    change -(↑(u / n x):ℤ) - (if u % n x = 0 then (0:ℤ) else 1) = _
    conv => rhs; rw [eq,Int.neg_ediv]
    simp only [← Int.natCast_ediv,Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero,
      Int.sign_eq_one_of_pos (show (0:ℤ) < n x by exact_mod_cast hk x)]
  · rw [Int.natCast_ediv,show ((a x).toNat:ℤ) = a x by omega]

end Runs
end SAP.Runtime
