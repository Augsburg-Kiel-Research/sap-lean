/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeConfig

@[expose] public section

/-! # Cell probabilities and multipliers for a legal move -/
namespace SAP.Runtime
open Cells

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}


variable {i : ∀ x, (D x).Label} {c : ∀ x, Fin (k x)}

theorem HasConfig.allowed (h : HasConfig e D C) (hi : HasJob e D i)
    (hc : Runs e (fun x => (c x).val)) :
    Runs e (fun x => (C x).allowed (i x) (c x)) :=
  (h.permit id (Runs.input _) (c := c) hi hc).and
    ((hi.profit.le h.price).conj (hi.height.le (h.delta.mul (h.width.apply (i := c) hc))))

theorem HasConfig.z (h : HasConfig e D C) (hi : HasJob e D i)
    (hc : Runs e (fun x => (c x).val)) :
    Runs e (fun x => (C x).z (i x) (c x)) :=
  (h.tokens.cast.mul hi.height).div (h.width.apply (i := c) hc)

private theorem floor_le {ι : Type} {X : Instance ι} {m k : ℕ}
    (C : Fixed.Config X m k) (i : ι) (c : Fin k) (ok : C.allowed i c) :
    ⌊C.z i c⌋₊ ≤ C.n := by
  have hh := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2).2
  have he : Cells.delta C.η ≤ 1 :=
    (delta_le_cube _).trans (pow_le_one₀ C.accuracy.le (by linarith [C.upper]))
  have h : X.height i ≤ C.width c :=
    hh.trans (mul_le_of_le_one_left (C.positive c).le he)
  have hz : C.z i c ≤ C.n :=
    (div_le_iff₀ (C.positive c)).mpr (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  exact_mod_cast (Nat.floor_le (C.z_nonneg i c)).trans hz

structure HasCoin (e : Ω → R) (η z : Ω → ℚ) : Prop where
  eta : Runs e η
  amount : Runs e z
  units : Runs e (fun x => ⌊z x⌋₊)

theorem HasConfig.coin (h : HasConfig e D C) (hi : HasJob e D i)
    (hc : Runs e (fun x => (c x).val)) (ok : ∀ x, (C x).allowed (i x) (c x)) :
    HasCoin e (fun x => (C x).η) (fun x => (C x).z (i x) (c x)) :=
  ⟨h.eta,h.z (c := c) hi hc,(h.z (c := c) hi hc).floor h.tokens
    (fun x => (C x).z_nonneg _ _) (fun x => floor_le _ _ _ (ok x))⟩

namespace HasCoin
variable {η z : Ω → ℚ}

theorem frac (h : HasCoin e η z) :
    Runs e (fun x => Coin.frac (z x)) := h.amount.sub h.units.cast

theorem prob (h : HasCoin e η z) (b : Bool) :
    Runs e (fun x => Coin.prob (z x) b) := by
  cases b
  · exact (Runs.const 1).sub h.frac
  · exact h.frac

theorem factor (h : HasCoin e η z) (b : Bool) :
    Runs e (fun x => Coin.factor (η x) (z x) b) := by
  have den := (Runs.const 1).add (((Runs.const 1).sub h.frac).mul h.eta)
  cases b
  · exact ((Runs.const 1).add h.eta).div den
  · exact (Runs.const 1).div den

theorem tokens (h : HasCoin e η z) (b : Bool) :
    Runs e (fun x => Coin.tokens (z x) b) := by
  cases b
  · exact h.units
  · exact h.units.plus (.const 1)

end HasCoin

end SAP.Runtime
