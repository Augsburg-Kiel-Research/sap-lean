/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerNegatives

@[expose] public section

/-! # Explicit uniform column and noise samples

The uniform sample types record multiplicities, so no rational probability
needs to be rounded. Resampling with probability 1/s suffices.
-/

namespace SAP.Lower
open Finset

theorem sum_coord {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (i : A) (f : B → ℚ) :
    (∑ y : A → B, f (y i)) =
    (∑ b, f b) * (Fintype.card ({j : A // j ≠ i} → B) : ℚ) := by
  let e := Equiv.piSplitAt i (fun _ => B)
  have he := e.sum_comp (fun z => f z.1)
  simp only [e,Equiv.piSplitAt_apply,Fintype.sum_prod_type,sum_const,card_univ,
    nsmul_eq_mul,←mul_sum] at he
  rw [he,mul_comm]

theorem coord_mean {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (i : A) (f : B → ℚ) (c : ℚ) (h : (∑ b, f b) = c*Fintype.card B) :
    (∑ y : A → B, f (y i)) = c*Fintype.card (A → B) := by
  rw [sum_coord,h,Fintype.card_congr (Equiv.piSplitAt i (fun _ => B)),
      Fintype.card_prod,Nat.cast_mul,mul_assoc]

namespace Sampler

abbrev Atom := Unit ⊕ Fin 4 × Fin 5
abbrev Coin := Fin 2 ⊕ Fin 5
abbrev Noise (s : ℕ) := Fin s × Coin
abbrev Draw (L : Type) (s : ℕ) := (L → Atom) × (Fin 4 → L → Noise s)

def column : Atom → Column
  | .inl _ => none
  | .inr z => some z.1

def fresh : Coin → ℚ
  | .inl _ => 1
  | .inr _ => 0

def resampled {s : ℕ} (a : Noise s) : Prop := a.1.val = 0

instance {s : ℕ} (a : Noise s) : Decidable (resampled a) := Nat.decEq _ _

def noisy {s : ℕ} (a : Noise s) (b : ℚ) : ℚ :=
  if resampled a then fresh a.2 else b

theorem atom_mean (i : Fin 4) :
    (∑ z : Atom, (1 - Column.bit (column z) i)) = t*Fintype.card Atom := by
  rw [sum_sub_distrib,sum_const,Fintype.sum_sum_type,Fintype.sum_prod_type]
  norm_num [column,Column.bit,Atom,Fintype.card_sum,t]

theorem coin_mean : (∑ a : Coin, (1-fresh a)) = t*Fintype.card Coin := by
  rw [Fintype.sum_sum_type]
  norm_num [fresh,Coin,Fintype.card_sum,t]

theorem noise_fraction (s : ℕ) (hs : 0 < s) :
    (∑ a : Noise s, if resampled a then (1:ℚ) else 0) = (1/(s:ℚ))*Fintype.card (Noise s) := by
  rw [Fintype.sum_prod_type]
  have he : ∀ i : Fin s, (i.val = 0) ↔ i = ⟨0,hs⟩ :=
    fun i => ⟨fun h => Fin.ext h,fun h => by rw [h]⟩
  simp [resampled,he,Noise]
  field_simp

theorem noisy_mean (s : ℕ) (i : Fin 4) :
    (∑ z : Atom, ∑ a : Noise s, (1 - noisy a (Column.bit (column z) i))) =
      t * Fintype.card Atom * Fintype.card (Noise s) := by
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  have he : ∀ k : Fin s, (∑ z : Atom, ∑ c : Coin,
      (1 - noisy (k,c) (Column.bit (column z) i))) = t*Fintype.card Atom*Fintype.card Coin := by
    intro k
    by_cases hk : k.val = 0
    · simp only [noisy,resampled,hk,ite_true,coin_mean,sum_const,card_univ,nsmul_eq_mul]
      ring
    · simp only [noisy,resampled,hk,ite_false,sum_const,card_univ,nsmul_eq_mul,←mul_sum,atom_mean]
      ring
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Noise,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul]
  ring


variable {L : Type} [Fintype L] [DecidableEq L] {s : ℕ}

def read (r : Draw L s) (j : Fin 4) (l : L) : ℚ :=
  noisy (r.2 j l) (Column.bit (column (r.1 l)) j)

omit [Fintype L] [DecidableEq L] in
theorem binary (r : Draw L s) (j : Fin 4) (l : L) : read r j l = 0 ∨ read r j l = 1 := by
  unfold read noisy
  split
  · cases (r.2 j l).2 <;> simp [fresh]
  · unfold Column.bit;split <;> simp

theorem draw_mean (s : ℕ) (j : Fin 4) (l : L) :
    (∑ r : Draw L s, (1 - read r j l)) = t*Fintype.card (Draw L s) := by
  let B := Fintype.card ({i : L // i ≠ l} → Noise s)
  let C := Fintype.card ({i : Fin 4 // i ≠ j} → L → Noise s)
  let F := fun z (a : Noise s) => (1 - noisy a (Column.bit (column z) j))
  have he : ∀ z, (∑ y : Fin 4 → L → Noise s, F z (y j l)) =
      (∑ a : Noise s, F z a) * B * C := by
    intro z
    rw [sum_coord j (fun g : L → Noise s => F z (g l)),sum_coord l (F z)]
  change (∑ r : Draw L s, F (r.1 l) (r.2 j l)) = _
  rw [Fintype.sum_prod_type]
  simp only [he,← sum_mul]
  rw [sum_coord l (fun z => ∑ a : Noise s, F z a), noisy_mean]
  unfold Draw
  conv_rhs =>
    rw [Fintype.card_prod,Fintype.card_congr (Equiv.piSplitAt j (fun _ => L → Noise s)),
      Fintype.card_prod,Fintype.card_congr (Equiv.piSplitAt l (fun _ => Atom)),
      Fintype.card_congr (Equiv.piSplitAt l (fun _ => Noise s)),Fintype.card_prod,Fintype.card_prod]
  unfold B C
  push_cast
  ring

theorem draw_noise (hs : 0 < s) (j : Fin 4) (l : L) :
    (∑ r : Draw L s, if resampled (r.2 j l) then (1:ℚ) else 0) =
      (1/(s:ℚ))*Fintype.card (Draw L s) := by
  have he := coord_mean l (fun a : Noise s => if resampled a then (1:ℚ) else 0) _
    (noise_fraction s hs)
  have he' := coord_mean j (fun g : L → Noise s => if resampled (g l) then (1:ℚ) else 0) _ he
  rw [Fintype.sum_prod_type]
  simp only [he',sum_const,card_univ,nsmul_eq_mul,Draw,Fintype.card_prod,Nat.cast_mul]
  ring

end Sampler
end SAP.Lower
