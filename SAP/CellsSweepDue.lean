/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepTable

@[expose] public section

/-! A comparison deposits the profit of a task on each window that contains its entire lifetime. Splitting at an ordinary slot preserves all higher claims. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


open Tiny.Layer (contained credit)
structure Comparison (D : Job X m) (L : Scene ι) (w : ι → ℕ) (pay : ℤ → ι → ℚ) : Prop where
  sample : Sample D.T D.R D.M L w
  side : L.a = D.side
  avoid : ∀ g i, pay g i ≠ 0 → ∀ t, t < m → L.Ordinary D.T D.R (level D.a g) t →
    ¬Here D.T i t
  central : ∀ g l v, L.Quiet D.T l v → credit D.T (pay g) l v ≤ X.value (D.seed l v).tasks
  fraction : ∀ g l v, l < v → v ≤ m →
    ∃ x, Fractional X (Palette.board D.T D.R D.a g).width accuracy x ∧
      (∀ i c, 0 < x i c → inside D.T l (v-1) i ∧ L.Permit X D.a g i (Palette.index D.R D.a g c).val) ∧
      credit D.T (pay g) l v ≤ credit D.T (pay (g+1)) l v + (1-11*accuracy)*fractionalValue X x

def due (D : Job X m) (L : Scene ι) (w : ι → ℕ) (pay : ℤ → ι → ℚ) (g : ℤ) (l v : ℕ) :=
  L.earnings X w l v + credit D.T (pay g) l v

variable {pay : ℤ → ι → ℚ}

namespace Comparison
variable (h : Comparison D L w pay)
include h

theorem single (ht : t < m) (ho : L.Ordinary D.T D.R (level D.a g) t) :
    due D L w pay g t (t+1) = X.value (L.paid w t) := by
  have hh : credit D.T (pay g) t (t+1) = 0 := by
    apply sum_eq_zero
    intro i _
    split
    next hi =>
      by_contra hn
      have hh := D.T.length i
      unfold contained at hi
      exact h.avoid _ _ hn t ht ho ⟨by omega,by omega⟩
    rfl
  rw [due,hh,add_zero]
  simp [earnings]

omit h in
theorem split (hl : l ≤ s) (hu : s ≤ v)
    (hk : ∀ i, pay g i ≠ 0 → D.T.last i < s ∨ s ≤ D.T.first i) :
    due D L w pay g l v = due D L w pay g l s + due D L w pay g s v := by
  have hh : credit D.T (pay g) l v = credit D.T (pay g) l s + credit D.T (pay g) s v := by
    rw [credit,credit,credit,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hn : pay g i = 0
    · simp [hn]
    have hi := D.T.length i
    have h' := hk i hn
    unfold contained
    split_ifs <;> first | omega | simp
  rw [due,due,due,hh,earnings_split hl hu]
  ring

theorem suffix (hl : l < v) (hu : v ≤ m) (ho : L.Ordinary D.T D.R (level D.a g) l) :
    due D L w pay g l v = X.value (L.paid w l) + due D L w pay g (l+1) v := by
  rw [split (D := D) (s := l+1) (Nat.le_succ _) hl, h.single (hl.trans_le hu) ho]
  intro i hi
  have hh := h.avoid _ _ hi _ (hl.trans_le hu) ho
  unfold Here at hh
  omega

theorem before (hl : l ≤ s) (hu : s < v) (hm : v ≤ m)
    (ho : L.Ordinary D.T D.R (level D.a g) s) :
    due D L w pay g l v = due D L w pay g l s + due D L w pay g s v := by
  apply split (D := D) hl hu.le
  intro i hi
  have hh := h.avoid _ _ hi _ (hu.trans_le hm) ho
  unfold Here at hh
  omega

end Comparison

end Scene
end SAP.Quantitative.Saturation
