/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerInsert

@[expose] public section

/-!
Greedy allocation by an arbitrary priority, including ties.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation
namespace Rack
variable {ι : Type} {X : Instance ι} {Z : Rack} {u : Finset ι}
    {opts opt₁ opt₂ : ι → Finset Z.Id} {credit credit₁ credit₂ : ι → ℚ}
    {cap cap₁ cap₂ : Z.Id → ℚ}

variable [DecidableEq ι]

theorem greedy (key : ι → ℚ) (hc : ∀ i ∈ u, 0 < credit i)
    (hn : ∀ p, 0 ≤ cap p) (ho : ∀ i ∈ u, (opts i).Nonempty)
    (h : ∀ i ∈ u, ∀ v ⊆ u, (∀ j ∈ v, X.Meet i j ∧ key j ≤ key i ∧
        ∃ p ∈ opts i, p ∈ opts j) →
      ∑ j ∈ v, credit j * X.height j ≤ ∑ p ∈ opts i, cap p * Z.width p) :
    Z.Plan X u opts credit cap := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    rcases u.eq_empty_or_nonempty with rfl|hu
    · refine ⟨fun _ _ => 0,by simp,by simp,by simp,?_⟩
      intro v hv _ _ p
      rw [sum_const_zero]
      exact mul_nonneg (hn _) (Z.width_pos _).le
    obtain ⟨i,hi,hm⟩ := u.exists_max_image key hu
    have sub : u.erase i ⊆ u := erase_subset _ _
    obtain ⟨y,hy⟩ := ih _ (erase_ssubset hi) (fun _ hj => hc _ (sub hj))
      (fun _ hj => ho _ (sub hj)) (fun _ hj v hv => h _ (sub hj) v (hv.trans sub))
    let v := (u.erase i).filter fun j => X.Meet i j ∧ ∃ p ∈ opts i, p ∈ opts j
    have hv : v ⊆ u.erase i := filter_subset _ _
    have hin : i ∉ u.erase i := notMem_erase _ _
    rw [← insert_erase hi]
    apply hy.insert hin (hc i hi) v hv
    · intro j hj hm p hp hq
      exact mem_filter.mpr ⟨hj,hm,p,hp,hq⟩
    rw [← sum_insert (s := v) (a := i) (f := fun j => credit j * X.height j)
      (fun h => hin (hv h))]
    apply h i hi _ (insert_subset hi (hv.trans sub))
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · obtain ⟨p,hp⟩ := ho j hi
      exact ⟨⟨X.valid _,X.valid _⟩,le_rfl,p,hp,hp⟩
    exact ⟨(mem_filter.mp hj).2.1,hm _ (sub (hv hj)),(mem_filter.mp hj).2.2⟩

end Rack
end
end SAP.Quantitative.Owner
