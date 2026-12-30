/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerMeansValue

@[expose] public section

/-! # Uniform bounds on interval arguments and positive denominators -/

namespace SAP.Lower.Box

theorem ceil_bound {a b k : ℕ} (hb : 0 < b) : ceil a b ≤ k ↔ a ≤ k*b := by
  unfold ceil
  rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hb,Nat.succ_mul]
  omega

theorem ceil_mono {a b c d : ℕ} (ha : a ≤ c) (hb : d ≤ b) (hd : 0 < d) :
    ceil a b ≤ ceil c d :=
  (ceil_bound (hd.trans_le hb)).mpr
    (ha.trans (((ceil_bound hd).mp le_rfl).trans (Nat.mul_le_mul_left _ hb)))

def Within (a b : Box) : Prop := b.lo ≤ a.lo ∧ a.hi ≤ b.hi

variable {a b c d : Box}

theorem Within.self (a : Box) : a.Within a := ⟨le_rfl,le_rfl⟩

theorem Within.trans (ha : a.Within b) (hb : b.Within c) : a.Within c :=
  ⟨hb.1.trans ha.1,ha.2.trans hb.2⟩

theorem Within.add (ha : a.Within c) (hb : b.Within d) : (a+b).Within (c+d) :=
  ⟨Nat.add_le_add ha.1 hb.1,Nat.add_le_add ha.2 hb.2⟩

theorem Within.sub (ha : a.Within c) (hb : b.Within d) : (a-b).Within (c-d) :=
  ⟨tsub_le_tsub ha.1 hb.2,tsub_le_tsub ha.2 hb.1⟩

theorem Within.mul (ha : a.Within c) (hb : b.Within d) : (a*b).Within (c*d) :=
  ⟨Nat.div_le_div_right (Nat.mul_le_mul ha.1 hb.1),
    ceil_mono (Nat.mul_le_mul ha.2 hb.2) le_rfl (by norm_num [scale])⟩

theorem Within.div (ha : a.Within c) (hb : b.Within d)
    (hp : 0 < d.lo) (hp' : 0 < b.hi) : (a/b).Within (c/d) :=
  ⟨(Nat.div_le_div_right (Nat.mul_le_mul_right scale ha.1)).trans
      (Nat.div_le_div_left hb.2 hp'),
    ceil_mono (Nat.mul_le_mul_right scale ha.2) hb.1 hp⟩

theorem Within.sqrt (ha : a.Within c) : a.sqrt.Within c.sqrt :=
  ⟨Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ ha.1),
    Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ ha.2))⟩

theorem Within.pos (ha : a.Within c) (hp : 0 < c.lo) : 0 < a.lo := hp.trans_le ha.1

theorem Holds.ordered {x : ℝ} (ha : a.Holds x) : a.lo ≤ a.hi :=
  by exact_mod_cast ha.1.trans ha.2

theorem Holds.upper {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) (hu : a.hi ≤ b.lo) :
    x ≤ y := (mul_le_mul_iff_right₀ positive).mp
      (ha.2.trans ((Nat.cast_le.mpr hu).trans hb.1))

def full (h : Box) : Box := ⟨0,h.hi⟩

theorem cell_within (h : Box) (n i : ℕ) (hi : i < n) :
    (cell h n i).Within (full h) := by
  refine ⟨Nat.zero_le _,?_⟩
  have hp : 0 < scale := by norm_num [scale]
  apply (ceil_bound hp).mpr
  refine Nat.mul_le_mul_left _ ?_
  exact (ceil_bound (show 0 < n by omega)).mpr
    ((Nat.mul_le_mul_right _ hi).trans (Nat.mul_comm n scale).le)

end SAP.Lower.Box
