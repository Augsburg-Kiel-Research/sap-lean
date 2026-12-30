/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionSpan

@[expose] public section

/-! The same omitted-block argument as in the second comparison, on
blocks of 256 dyadic indices. This gives room for the finer mesh used
by explicit bundles. -/
namespace SAP.Position
open Finset
open Tiny (group first level pow2 omitted)
open Quantitative.Cutoff (e η n)

def bucket (s : ℚ) := level s / 256
def levels (a : ℕ) (g : ℤ) := Ico (256*first a g-40005) (256*(first a (g+1)-306))
def palette (r : ℚ) (a : ℕ) (g : ℤ) : Finset Place :=
  (univ ×ˢ (levels a g ×ˢ (univ : Finset (Fin (grid.n+1))))).filter fun p => grid.right p.2 ≤ r

variable {a : ℕ} {g g' : ℤ} {r : ℚ} {p q : Place}

theorem member : p ∈ palette r a g ↔ p.2.1 ∈ levels a g ∧ grid.right p.2 ≤ r := by
  simp [palette]

theorem size (r : ℚ) (a : ℕ) (g : ℤ) :
    (palette r a g).card ≤ 2 * (256*306*n * (grid.n+1)) := by
  have he : (levels a g).card ≤ 256*306*n := by
    rw [levels,Int.card_Ico,first,first,mul_add (n:ℤ),mul_one]
    omega
  apply (card_filter_le _ _).trans
  rw [card_product,card_product,card_univ,card_univ,Fintype.card_bool,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)

theorem disjoint (h : g < g') (hp : p ∈ palette r a g) (hq : q ∈ palette r a g') :
    grid.right p.2 ≤ grid.left q.2 := by
  have hu := (mem_Ico.mp (member.mp hp).1).2
  have hl := (mem_Ico.mp (member.mp hq).1).1
  have := Tiny.first_mono a (show g+1 ≤ g' by omega)
  exact grid.order p.2 q.2 (.inl (by omega))

theorem offered_above (hp : p ∈ palette r a g) {s : ℚ} (hs : 0 < s)
    (hh : g < group a (bucket s)) : grid.right p.2 ≤ grid.γ*s/2 := by
  have hu := (mem_Ico.mp (member.mp hp).1).2
  have hf := Tiny.first_mono a (show g+1 ≤ group a (bucket s) by omega)
  have hl := (Tiny.bounds a (bucket s)).1
  have hk : p.2.1 + 20002 ≤ level s := by unfold bucket at *; omega
  have h := (Tiny.mono.monotone hk).trans (Tiny.bracket hs).1
  apply (grid.band p.2).2.trans
  rw [Tiny.succ]
  apply (mul_le_of_le_one_left (by linarith [Tiny.positive p.2.1])
    (show 1-3*grid.γ ≤ 1 by linarith [grid.pos])).trans
  have eq : grid.γ*pow2 (p.2.1+20002)/2 = 2*pow2 p.2.1 := by
    rw [pow2,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),
      show (2:ℚ)^(20002:ℤ) = 2^20000 * 2^2 from
        (zpow_natCast (2:ℚ) 20002).trans (pow_add _ 20000 2)]
    have he : grid.γ*(2:ℚ)^20000 = 1 := by
      rw [mul_comm]
      simpa only [grid,Nat.cast_pow,Nat.cast_ofNat] using grid.unit
    change _ = 2*(2:ℚ)^p.2.1
    rw [← mul_assoc,← mul_assoc,mul_right_comm grid.γ,he]
    ring
  rw [← eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h grid.pos.le) (by norm_num)

variable {ι : Type} {P : Classes ι} {z : ι → Choice} {i : ι}

theorem listed (ha : a ∈ range n) (h : omitted (bucket (P.room i)) ≠ a)
    (loc : FitsPath P z i p) : p ∈ palette P.r a (group a (bucket (P.room i))) := by
  obtain ⟨hl,hu⟩ := loc.1
  have hh := Tiny.retained ha h
  have hm := (Tiny.bounds a (bucket (P.room i))).1
  unfold bucket at *
  exact member.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,loc.2.1⟩

def kept (P : Classes ι) (V : Finset ι) (a : ℕ) :=
  V.filter fun i => omitted (bucket (P.room i)) ≠ a
def tasks (P : Classes ι) (V : Finset ι) (a : ℕ) (g : ℤ) :=
  (kept P V a).filter (fun i => group a (bucket (P.room i)) = g)
def mark (P : Classes ι) (a : ℕ) (j : ι) := group a (bucket (P.residual j))

theorem shift (P : Classes ι) (V : Finset ι) :
    ∃ a ∈ range n, (1-e)*P.X.value V ≤ P.X.value (kept P V a) := by
  let lost (a : ℕ) := ∑ i ∈ V, if omitted (bucket (P.room i)) = a then P.X.profit i else 0
  have avg : ∑ a ∈ range n, lost a ≤ ∑ _a ∈ range n, e*P.X.value V := by
    unfold lost
    rw [sum_comm,sum_const,card_range,nsmul_eq_mul,←mul_assoc,
      show (n:ℚ)*e = 1 from Tiny.trial.unit,one_mul]
    exact le_of_eq (sum_congr rfl fun i _ => sum_ite_eq_of_mem _ _ _ (Tiny.omitted_mem _))
  obtain ⟨a,ha,hl⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr Tiny.shifts_pos.ne') avg
  have sum : lost a + P.X.value (kept P V a) = P.X.value V := by
    unfold lost kept Instance.value
    rw [← sum_filter]
    exact sum_filter_add_sum_filter_not _ _ _
  exact ⟨a,ha,by linarith⟩

theorem active {y : ι → ℝ} {V : Finset ι} (hy : P.X.Fits P.s y) (hs : V ⊆ P.near)
    (hi : i ∈ tasks P V a g) :
    (∃ j ∈ P.marks i, mark P a j = g) ∧
      ∀ j ∈ P.marks i, 0 < P.residual j ∧ g ≤ mark P a j := by
  obtain ⟨hk,he⟩ := mem_filter.mp hi
  have hn := hs (mem_filter.mp hk).1
  obtain ⟨j,hj,h⟩ := P.witness hn
  refine ⟨⟨j,hj,by rwa [mark,h]⟩,?_⟩
  intro l hl
  have hp := (P.X.pos i).trans_le (Classes.room_bounds hy hn).1
  have hm := P.minimum hl
  have hb : bucket (P.room i) ≤ bucket (P.residual l) := by
    have := Tiny.order hp hm
    unfold bucket
    omega
  exact ⟨hp.trans_le hm,he ▸ Tiny.group_mono a hb⟩

end SAP.Position
