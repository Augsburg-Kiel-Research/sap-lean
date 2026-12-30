/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerQuantile

@[expose] public section

/-! # Enclosing a primitive by applying the mean value theorem cell by cell -/

namespace SAP.Lower.Box
open Set
noncomputable section

def Encloses (n : ℕ) (h : Box) (v : ℝ) (g : Box → Box) (f : ℝ → ℝ) : Prop :=
  ∀ i < n, ∀ s ∈ Icc ((i:ℝ)/n) (((i:ℝ)+1)/n), (g (cell h n i)).Holds (f (v*s))

theorem quadrature_primitive (n : ℕ) (hn : 0 < n) {h : Box} {v : ℝ} (hh : h.Holds v)
    {g : Box → Box} {f : ℝ → ℝ} (he : Encloses n h v g f)
    (F : ℝ → ℝ) (c : ℝ) (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt F (-c*f (v*s)) (v*s)) :
    ∃ r : ℝ, (quadrature n h g).Holds r ∧ F v = F 0 - c*r := by
  let z := fun i : ℕ => (i:ℝ)/n
  have hp : (0:ℝ) < n := by positivity
  have hf : ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun t => F (v*t)) ((-c*f (v*s))*v) s := by
    intro s hs
    exact ((hd s hs).comp s ((hasDerivAt_id' s).const_mul v)).congr_deriv (by ring)
  have hc : ∀ i : ℕ, ∃ s : ℝ, i < n →
      (g (cell h n i)).Holds (f (v*s)) ∧ F (v*z (i+1)) - F (v*z i) = (-c*f (v*s))*v/n := by
    intro i
    by_cases hi : i < n
    · have hlt : z i < z (i+1) := (div_lt_div_of_pos_right (by exact_mod_cast i.lt_succ_self) hp)
      have hs : Icc (z i) (z (i+1)) ⊆ Icc (0:ℝ) 1 :=
        Icc_subset_Icc (by unfold z;positivity) ((div_le_one hp).mpr (by exact_mod_cast hi))
      obtain ⟨s,hmem,hq⟩ := exists_hasDerivAt_eq_slope (fun t => F (v*t))
        (fun s => (-c*f (v*s))*v) hlt
        (fun t ht => (hf t (hs ht)).continuousAt.continuousWithinAt)
        (fun t ht => hf t (hs (Ioo_subset_Icc_self ht)))
      refine ⟨s,fun _ => ⟨he i hi s ?_,?_⟩⟩
      · simpa only [z,Nat.cast_succ] using Ioo_subset_Icc_self hmem
      · have ha : z (i+1)-z i = 1/(n:ℝ) := by unfold z;push_cast;ring
        rw [←(eq_div_iff (sub_pos.mpr hlt).ne').mp hq,ha]
        ring
    · exact ⟨0,fun h => (hi h).elim⟩
  choose s hs using hc
  refine ⟨_,quadrature_holds hh hn g (fun i => f (v*s i)) (fun i hi => (hs i hi).1),?_⟩
  have he' : (∑ i ∈ Finset.range n, (F (v*z (i+1)) - F (v*z i))) =
      ∑ i ∈ Finset.range n, (-c*v/(n:ℝ)) * f (v*s i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(hs i (Finset.mem_range.mp hi)).2]
    ring
  rw [Finset.sum_range_sub (fun i => F (v*z i)),←Finset.mul_sum] at he'
  have hn' : z n = 1 := div_self hp.ne'
  rw [hn',show z 0 = 0 by simp [z],mul_one,mul_zero] at he'
  rw [div_eq_mul_inv] at he' ⊢
  linarith

end
end SAP.Lower.Box
