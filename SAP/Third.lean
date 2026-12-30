/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PlacementLift
public import SAP.GapMarks

@[expose] public section

/-! Connect the third geometric comparison to the quantitative scores.
The two inputs still needed are a contact deletion and a dissection for
each comparison on the lists. Neither is used by the program itself. -/
namespace SAP.Contact
open Dissection Finset
variable {ι : Type} [DecidableEq ι] (P : Classes ι) (γ : ℚ)
  (M : Menu (Place P.X)) (root : Disk (Place P.X)) (S G : List ℚ) (ids : List ι)

open Classical Payments in
def Isolates : Prop :=
  ∀ (l u : Finset ι) (a : Answer ι), l ⊆ P.J → u ⊆ P.J → Listing P.X (large P) l u P.r S G a →
    ∀ t : Finset (Place P.X), Legal (data P.X).ok t →
      (∀ p ∈ t, p ∈ candidates P.X ids S G ∧ Witness P p.val.1 p.val.2.2 ∧
        p.val.2.1 = a.addr p.val.1) → t.image (data P.X).name = a.tasks →
      ∃ (B : Bands (Place P.X)) (iso : Finset (Bands.Segment (Place P.X))),
        (segments t B.pay \ iso).sum (cost t (data P.X).weight B.pay) ≤
          γ / 4 * (segments t B.pay).sum (cost t (data P.X).weight B.pay) ∧
        M.Tree (data P.X).ok (keep t B.pay iso) root

variable {P γ} {y : ι → ℝ} {K q : ℕ}

theorem third_score (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (hd : P.r < P.d) (hd' : 0 < P.d) (hm : P.d + P.r ≤ P.X.capacity)
    (hq : P.X.capacity ≤ q*P.d) (ht : 0 < P.τ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (all : ∀ i, i ∈ ids)
    (left : Trim P.X (low P y) y P.τ γ K)
    (right : Trim P.X (high P y) (reflect P.X y) P.τ γ K)
    (lists : M.ids = candidates P.X ids (positions P.τ (ids.map P.X.height) K)
      (largeList P.X P.d ids (positions P.τ (ids.map P.X.height) K) q))
    (frame : ∀ p ∈ M.ids, p ∈ root.inside)
    (iso : Isolates P γ M root (positions P.τ (ids.map P.X.height) K)
      (largeList P.X P.d ids (positions P.τ (ids.map P.X.height) K) q) ids) :
    (1-γ)^2*P.rowC ≤ P.X.value (M.solve (data P.X) root).tasks := by
  classical
  obtain ⟨l,u,a,hL,hU,ha,hv⟩ := third hy hr hd hd' hm hq ht hg ids all left right
  obtain ⟨t,legal,valid,he,eq⟩ := lift hy ha all
  obtain ⟨B,I,loss,tree⟩ := iso l u a (hL.trans (filter_subset _ _)) (hU.trans (filter_subset _ _)) ha t legal valid he
  have mem (p) (hp : p ∈ t) : p ∈ M.ids := lists.symm ▸ (valid p hp).1
  have h := M.recover_paid (data P.X) root B I hg legal mem
    (fun p hp => frame p (mem p hp)) loss tree
  rw [eq] at h
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hg')).trans h

end SAP.Contact

namespace SAP.Quantitative.Cutoff
open Contact Dissection Finset
variable {ι : Type} (P : Classes ι)

theorem score_C (hp : 0 < P.X.value P.s) :
    (P.mass hp).C * (P.X.value P.s:ℝ) = 3*(P.rowC:ℝ) := by
  have hv : (P.X.value P.s:ℝ) ≠ 0 := (Rat.cast_pos.mpr hp).ne'
  simp only [Mass.C,Classes.mass,Classes.rowC,Rat.cast_add,add_mul,div_mul_cancel₀ _ hv]
  ring

theorem cover_C (hp : 0 < P.X.value P.s) {a : Answer ι}
    (h : (1-e)^2*P.rowC ≤ P.X.value a.tasks) :
    Covers P.X P.s [a] (P.mass hp).C := by
  refine ⟨a,List.mem_singleton_self _,?_⟩
  have hc : P.rowC ≤ P.X.value P.s := by
    unfold Classes.rowC
    linarith only [P.parts,P.X.value_nonneg P.I,P.X.value_nonneg P.S]
  have h' : (1-f)^2*(P.rowC:ℝ) ≤ P.X.value a.tasks := by
    rw [← cast_e]
    exact_mod_cast h
  have he : (0:ℝ) ≤ f := by norm_num [f]
  have hs : (0:ℝ) < P.X.value P.s := Rat.cast_pos.mpr hp
  have hn : (0:ℝ) ≤ P.rowC := by
    apply Rat.cast_nonneg.mpr
    exact add_nonneg (add_nonneg (P.X.value_nonneg _) (P.X.value_nonneg _)) (P.X.value_nonneg _)
  rw [sub_mul,score_C]
  linarith only [h',mul_nonneg (sq_nonneg f) hn,mul_nonneg he hs.le,
    mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ) |>.mpr hc) he]

end SAP.Quantitative.Cutoff
