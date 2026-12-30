/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerProtected

@[expose] public section

/-!
A single shift bounds the total weight exposed to bin boundaries.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation.Sample (ind atom)
namespace Data
variable {ι : Type} [DecidableEq ι] (Q : Data ι)

def outside (a : ℕ) := (Q.side Q.a).filter fun i => ¬ Inner a (Q.s i)
def inside (a : ℕ) := (Q.side Q.a).filter fun i => Inner a (Q.s i)

theorem split (a : ℕ) : wt Q.P (Q.inside a) + wt Q.P (Q.outside a) =
    wt Q.P (Q.side Q.a) := by
  rw [Saturation.Sample.atoms,Saturation.Sample.atoms,Saturation.Sample.atoms]
  exact sum_filter_add_sum_filter_not _ _ _

theorem phases (x : ℚ) : loPhase x ≠ hiPhase x := by
  unfold loPhase hiPhase Saturation.Mesh.phase
  rw [mesh_n]
  omega

theorem shift (hp : 0 < Q.X.value Q.P.s) :
    ∃ a ∈ range mesh.N, wt Q.P (Q.outside a) ≤ binLoss*wt Q.P (Q.side Q.a) := by
  have one (u : ℕ) : (∑ a ∈ range mesh.N, ind (u = a)) ≤ 1 := by
    by_cases h : u ∈ range mesh.N
    · rw [sum_eq_single u]
      · exact (Saturation.Sample.ind_true rfl).le
      · exact fun _ _ he => Saturation.Sample.ind_false (Ne.symm he)
      · exact fun e => (e h).elim
    rw [sum_eq_zero (fun a ha => Saturation.Sample.ind_false (fun he : u = a => h (he.symm ▸ ha)))]
    norm_num
  have two (x : ℚ) : (∑ a ∈ range mesh.N, ind (¬Inner a x)) ≤ 2 := by
    refine le_trans (sum_le_sum (g := fun a => ind (loPhase x = a) + ind (hiPhase x = a))
      (fun a _ => ?_)) ?_
    · by_cases h : loPhase x = a <;> by_cases he : hiPhase x = a <;>
        simp [ind,Inner,h,he]
    · rw [sum_add_distrib]
      linarith only [one (loPhase x),one (hiPhase x)]
  apply exists_le_of_sum_le (nonempty_range_iff.mpr mesh.n0.ne')
  rw [sum_const,card_range,nsmul_eq_mul,←mul_assoc,
    show (mesh.N:ℝ)*binLoss = 2 by norm_num [mesh_n,binLoss,p]]
  simp only [outside,Saturation.Sample.atoms_filter Q.P,Saturation.Sample.atoms Q.P]
  rw [sum_comm,mul_comm,sum_mul]
  exact sum_le_sum fun i _ => by
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (two (Q.s i)) (Saturation.Sample.atom_nonneg Q.P hp i)

theorem beyond (c : Paint) (i : ι) (h : Q.lost c i) : ¬ Inner c.a (Q.s i) :=
  fun hc => h.elim (fun h => hc.1 h.1) (fun h => hc.2 h.1)

theorem distant (c : Paint) : Q.border c = (Q.outside c.a).filter (Q.lost c) := by
  ext i
  simp only [border,outside,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,Q.beyond c i h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

end Data
end
end SAP.Quantitative.Owner
