/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerIncome

@[expose] public section

/-!
Remaining credits avoid all ordinary slots. Only central credits can occur inside a terminal gap.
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


theorem avoids (ho : ∀ i, Cutoff.payment Q.P i ≠ 0 → ∀ A ∈ Q.P.H, ¬Q.X.Meet i A)
    {i : ι} (h : T.income a g i ≠ 0) (t : ℕ) (ht : t < m)
    (hs : U.scene.Ordinary S Q.P.r (Scene.level a g) t) (hi : Here S i t) : False := by
  by_cases hp : Cutoff.payment Q.P i = 0
  · have hh : i ∈ T.keep a ∧ g ≤ Palette.rank a (U.size i) := by
      by_contra hn
      exact h (by simp [income,hp,hn])
    have hd := (U.at_level (T.small (mem_filter.mp hh.1).1) a).2
    exact hd (U.scene.test_mono _ (Scene.level_mono a hh.2)
      (.inl ((U.physical.finds S i _).mpr ⟨⟨t,ht⟩,hi,hs⟩)))
  obtain ⟨A,hA,hS⟩ := hs.1
  exact ho i hp A (Data.propsH (Q := Q) hA).1 (hi.meet hS)

variable [Fintype ι]

theorem quiet (h : U.scene.Quiet S l v) (a : ℕ) (g : ℤ) :
    Tiny.Layer.credit S (T.income a g) l v = Tiny.Layer.credit S (Cutoff.payment Q.P) l v := by
  apply sum_congr rfl
  intro i _
  by_cases hi : contained S l v i
  · have hn : i ∉ T.keep a := by
      intro hk
      obtain ⟨A,ha,hm,_⟩ := Data.attainedS (T.small (mem_filter.mp hk).1)
      obtain ⟨t,ht,ht'⟩ := Scene.overlap S hm
      exact h.absent _ (hi.1.trans ht.1) (ht.2.trans_lt hi.2) A ⟨ha,ht'⟩
    simp [income,hn]
  simp [hi]

theorem comparison (D : Scene.Job Q.X m) (ha : D.a ∈ range Cutoff.n)
    (hr : D.R = Q.P.r) (hd : U.scene.a = D.side) (hl : U.scene.Listed D.M)
    (ho : ∀ i, Cutoff.payment Q.P i ≠ 0 → ∀ A ∈ Q.P.H, ¬Q.X.Meet i A)
    (hg : ∀ l v, Tiny.Layer.credit D.T (Cutoff.payment Q.P) l v ≤ Q.X.value (D.seed l v).tasks) :
    ∃ w, Scene.Comparison D U.scene w (T.income D.a) := by
  have hp : U.scene.Physical Q.X D.R := hr.symm ▸ U.physical
  obtain ⟨w,hw⟩ := hp.witnesses D.T
  refine ⟨w,⟨D.hr,D.hc,hl,hp,fun h => False.elim (Bool.false_ne_true h),hw⟩,hd,?_,?_,?_⟩
  · intro g i hi t ht hs
    rw [hr] at hs
    exact T.avoids D.T ho hi t ht hs
  · intro g l v h
    exact (T.quiet D.T h D.a g).trans_le (hg l v)
  intro g l v _ _
  rw [hr]
  exact T.local_fraction D.T ha g l v

end Trial
end
end SAP.Quantitative.Owner
