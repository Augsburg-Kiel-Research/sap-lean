/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerComparison

@[expose] public section

/-!
All positive retained scales occur above the lowest input rank.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Saturation Cells
open Tiny.Layer (contained)
open Path.Sweep (Here)
variable {ι : Type} [LinearOrder ι] {Q : Data ι} {c : Paint} {U : Layout Q c}
namespace Trial
variable (T : Trial U) {m : ℕ} (S : Schedule Q.X m) {a l v : ℕ} {g : ℤ}


variable [Fintype ι]

theorem active_rank (D : Scene.Job Q.X m) (h : Scene.Bottom D g) {i : ι}
    (hi : i ∈ T.keep D.a) : g+1 ≤ Palette.rank D.a (U.size i) := by
  have hs := T.small (mem_filter.mp hi).1
  have hh := h.scalar (U.size i) (U.scalar hs _) (U.size_pos hs)
  have he := (U.at_level hs D.a).1
  rw [U.test hs] at he
  exact le_of_not_gt fun hl => he.not_ge (le_trans
    (Scene.level_mono D.a (show Palette.rank D.a (U.size i)+1 ≤ g+1 from hl)) hh)

omit [Fintype ι] in
theorem all_here (u : Finset ι) : u.filter (contained S 0 m) = u := by
  exact filter_true_of_mem (fun i _ => ⟨Nat.zero_le _,S.ends i⟩)

theorem initial (D : Scene.Job Q.X m) (h : Scene.Bottom D g) :
    Tiny.Layer.credit D.T (T.income D.a (g+1)) 0 m =
    Tiny.Layer.credit D.T (Cutoff.payment Q.P) 0 m +
      (1-11*accuracy)*(T.keep D.a).sum T.prize := by
  have he (i : ι) : T.income D.a (g+1) i = Cutoff.payment Q.P i +
      (1-11*accuracy)*(if i ∈ T.keep D.a then T.prize i else 0) := by
    by_cases hi : i ∈ T.keep D.a
    · simp [income,hi,T.active_rank D h hi]
    simp [income,hi]
  rw [funext he,Tiny.Layer.credit_add,Tiny.Layer.credit_mul]
  have hc : ∀ i, contained D.T 0 m i := fun i => ⟨Nat.zero_le _,D.T.ends i⟩
  have hm : Tiny.Layer.credit D.T (fun i => if i ∈ T.keep D.a then T.prize i else 0) 0 m =
      (T.keep D.a).sum T.prize := by
    simp only [Tiny.Layer.credit,ite_eq_left (hc _),← sum_filter]
    rw [show univ.filter (fun i => i ∈ T.keep D.a) = T.keep D.a by ext; simp]
  rw [hm]

theorem lower (D : Scene.Job Q.X m) (h : Scene.Bottom D g) {w : ι → ℕ}
    (hs : Scene.Sample D.T D.R D.M U.scene w)
    (hc : Tiny.Layer.credit D.T (Cutoff.payment Q.P) 0 m = (1-Cutoff.e)^2*core Q)
    (hk : (1-Cutoff.e)*T.tasks.sum T.prize ≤ (T.keep D.a).sum T.prize) :
    T.benchmark ≤ U.scene.earnings Q.X w 0 m +
      Tiny.Layer.credit D.T (T.income D.a (g+1)) 0 m := by
  rw [T.initial D h,hc,hs.earnings_all,← add_assoc,benchmark]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (by norm_num [accuracy]))

end Trial
end
end SAP.Quantitative.Owner
