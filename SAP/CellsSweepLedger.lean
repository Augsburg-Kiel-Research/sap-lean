/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepSlice

@[expose] public section

/-! At every rank the cumulative tiny-task payment splits into current fractional cells and the higher remainder. It vanishes throughout any central gap. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section


open Tiny.Layer (contained credit)
open Cells
namespace View
variable {ι : Type} [LinearOrder ι] [Fintype ι] (Q : View ι)

def cashAt (a : ℕ) (g : ℤ) (i : ι) :=
  if i ∈ Q.levelSet a g then weight*Q.X.profit i else 0
def above (a : ℕ) (g : ℤ) (i : ι) :=
  if i ∈ Q.keep a ∧ g ≤ Palette.rank a (Q.scale i) then weight*Q.X.profit i else 0
def sweepPay (k a : ℕ) (g : ℤ) (i : ι) :=
  Q.bill k i + (1-11*accuracy)*Q.above a g i

variable {Q} {a : ℕ} {g : ℤ} {k : ℕ} {i : ι}

omit [Fintype ι] in
theorem advance (Q : View ι) (k a : ℕ) (g : ℤ) (i : ι) :
    Q.sweepPay k a g i = Q.sweepPay k a (g+1) i + (1-11*accuracy)*Q.cashAt a g i := by
  simp only [sweepPay,above,cashAt,levelSet,mem_filter]
  by_cases hi : i ∈ Q.keep a
  · rcases lt_trichotomy g (Palette.rank a (Q.scale i)) with he|he|he
    · simp [hi,he.le,he.ne',show g+1 ≤ Palette.rank a (Q.scale i) by omega]
    · simp [hi,he]
    simp [hi,he.not_ge,he.ne,show ¬g+1 ≤ Palette.rank a (Q.scale i) by omega]
  simp [hi]

omit [Fintype ι] in
theorem separate (Q : View ι) : Q.scene.Separate Q.X := by
  intro j hj k hk hn hm hle
  have hh := separated (Q := Q) hj hk hn hm (Rat.cast_le.mpr hle)
  apply (Rat.cast_le (K := ℝ)).mp
  change Q.h j ≤ ((Q.u k/2^100:ℚ):ℝ)
  push_cast
  unfold ρ at hh
  linarith only [hh,Q.X.height_pos j]

omit [Fintype ι] in
theorem picked (hi : Q.above a g i ≠ 0) : Q.Near i ∧ g ≤ Palette.rank a (Q.scale i) := by
  unfold above at hi
  split at hi
  next h => exact ⟨mem_filter.mp (mem_filter.mp h.1).1,h.2⟩
  contradiction

variable {m : ℕ} {T : Schedule Q.X m} {l v t : ℕ}

omit [Fintype ι] in
theorem avoids (hr : Q.P.r = Cutoff.radius Q.X k)
    (hi : Q.sweepPay k a g i ≠ 0) (ht : t < m)
    (ho : Q.scene.Ordinary T Q.P.r (Scene.level a g) t) :
    ¬Path.Sweep.Here T i t := by
  intro hh
  by_cases hb : Q.bill k i = 0
  · have h₀ : Q.above a g i ≠ 0 := by
      intro he
      simp [sweepPay,he,hb] at hi
    obtain ⟨hn,hs⟩ := picked h₀
    have hu := (Q.physical (hr.symm ▸ Cutoff.radius_small Q.X k)).finds T i (Scene.level a g)
    exact (at_level hn a).2 (Q.scene.test_mono _ (Scene.level_mono _ hs)
      (.inl (hu.mpr ⟨⟨t,ht⟩,hh,ho⟩)))
  obtain ⟨A,hA⟩ := ho.1
  exact Q.open_bill hr _ hb _ hA.1 (hh.meet hA.2)

theorem quiet (hq : Q.scene.Quiet T l v) (k a : ℕ) (g : ℤ) :
    credit T (Q.sweepPay k a g) l v = credit T (Q.bill k) l v := by
  apply sum_congr rfl
  intro i _
  by_cases hi : contained T l v i
  · have hh : Q.above a g i = 0 := by
      by_contra hn
      obtain ⟨A,ha⟩ := (picked hn).1.2
      have hh := alive.mp ha
      obtain ⟨u,hi',ha'⟩ := Scene.overlap T hh.2
      exact hq.absent _ (hi.1.trans hi'.1) (hi'.2.trans_lt hi.2) _ ⟨hh.1,ha'⟩
    simp [sweepPay,hh]
  simp [hi]

theorem fractional (hr : 2*Q.P.r < Q.X.capacity) (ha : a ∈ range Cutoff.n)
    (T : Schedule Q.X m) (k : ℕ) (g : ℤ) (l v : ℕ) :
    ∃ x, Fractional Q.X (Palette.board T Q.P.r a g).width accuracy x ∧
      (∀ i c, 0 < x i c → Scene.inside T l (v-1) i ∧
        Q.scene.Permit Q.X a g i (Palette.index Q.P.r a g c).val) ∧
      credit T (Q.sweepPay k a g) l v ≤ credit T (Q.sweepPay k a (g+1)) l v +
        (1-11*accuracy)*fractionalValue Q.X x := by
  obtain ⟨x,hx,he,hp⟩ := Q.assignment hr ha g
  obtain ⟨z,hz,hv,hh⟩ := Scene.byWindow T hx (p := Q.cashAt a g) he l v
  refine ⟨z,hz,?_,?_⟩
  · intro i c hi
    obtain ⟨h₁,h₂⟩ := hh _ _ hi
    exact ⟨⟨h₁.1,Nat.le_sub_one_of_lt h₁.2⟩,permit (hp _ _ h₂).1 (hp _ _ h₂).2⟩
  rw [←hv,←Tiny.Layer.credit_mul,←Tiny.Layer.credit_add]
  exact le_of_eq (congrArg (fun p => credit T p l v) (funext (Q.advance k a g)))

end View

end
end SAP.Quantitative.Saturation
