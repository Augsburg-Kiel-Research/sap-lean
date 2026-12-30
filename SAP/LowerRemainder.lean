/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerShape

@[expose] public section

/-! # From a local Hessian bound to the uniform cubic Taylor remainder -/

namespace SAP.Lower.Shape
open Set
noncomputable section

variable {J : Quad → ℝ} {g : Quad → Quad} {H : Quad → Fin 4 → Fin 4 → ℝ}

theorem difference (x v : Quad) {s M : ℝ} (hM : 0 ≤ M)
    (hl : ∀ B : ℝ, (∀ i, |v i| ≤ B) → ∀ i j, |H x i j - H (along x v s) i j| ≤ M*B) :
    secondOrder H x v 0 - (16*M)*(∑ i, |v i|^3) ≤ secondOrder H x v s := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  have hn := fun i => hk i (Finset.mem_univ _)
  have he : ∀ i j, (H x i j * v i * v j - H (along x v s) i j * v i * v j)
      ≤ M*|v k|^3 := by
    intro i j
    rw [←sub_mul,←sub_mul]
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul,abs_mul,pow_succ,sq,←mul_assoc,←mul_assoc]
    exact mul_le_mul (mul_le_mul (hl _ hn i j) (hn i) (abs_nonneg _) (by positivity))
      (hn j) (abs_nonneg _) (by positivity)
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => he i j))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at hh
  have hh' : |v k|^3 ≤ ∑ i, |v i|^3 :=
    Finset.single_le_sum (f := fun i => |v i|^3) (fun _ _ => by positivity) (Finset.mem_univ k)
  have h0 : along x v 0 = x := by ext; simp [along]
  unfold secondOrder
  rw [h0]
  linarith [mul_le_mul_of_nonneg_left hh' hM]

theorem taylor (A : Shape J g H) {η : ℝ} (hη : 0 < η) (hu : η < 1/2) :
    ∃ C, 0 ≤ C ∧ Taylor J η C := by
  obtain ⟨M,hM,hl⟩ := A.lip η hη hu
  refine ⟨16*M,by positivity,?_⟩
  intro x hx
  have hix : inside x := fun i =>
    ⟨hη.trans_le (hx i).1,(hx i).2.trans_lt (by linarith)⟩
  obtain ⟨r,hr,hz⟩ := A.scaled x hix
  refine ⟨g x,r,H x,hr,A.symmetric x hix,A.offdiag x hix,hz,?_⟩
  intro v hv
  have hb : ∀ s ∈ Icc (0:ℝ) 1, InBox η (along x v s) := by
    intro s hs i
    unfold along
    have hh := hv i
    dsimp only at hh
    constructor <;> nlinarith [(hx i).1,(hx i).2,hs.1,hs.2,hh.1,hh.2]
  have hi : ∀ s ∈ Icc (0:ℝ) 1, inside (along x v s) := fun s hs i =>
    ⟨hη.trans_le (hb s hs i).1,(hb s hs i).2.trans_lt (by linarith)⟩
  have he : ∀ s ∈ Ioo (0:ℝ) 1,
      secondOrder H x v 0 - (16*M)*(∑ i, |v i|^3) ≤ secondOrder H x v s := by
    intro s hs
    refine difference x v hM fun B hB => hl _ _ hx (hb s (Ioo_subset_Icc_self hs)) B ?_
    intro i
    unfold along
    rw [show x i - (x i+s*v i) = -(s*v i) by ring,abs_neg,abs_mul,abs_of_pos hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2.le).trans (hB i)
  have ht := scalar_taylor (fun s => J (along x v s)) (firstOrder g x v) (secondOrder H x v)
    (fun s hs => A.first x v s (hi s hs)) (fun s hs => A.second x v s (hi s hs))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) he
  have h0 : along x v 0 = x := by ext;simp [along]
  have h1 : along x v 1 = fun i => x i + v i := by ext;simp [along]
  simpa only [firstOrder,secondOrder,h0,h1] using ht

end
end SAP.Lower.Shape
