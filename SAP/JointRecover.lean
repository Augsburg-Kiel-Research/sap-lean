/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointSide

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

variable {R : Pins P y D a B} {U l u : Finset ι} {d : Bool} {w : ι → Bool}
    (h : Visible R U d w)

open Contact (large Place Listing flip reflect candidates)
open Contact.Drawing (bot top height center)
open Dissection
variable {L : List (Place P.X)} {t : Finset (Place P.X)} {p q : Place P.X}

variable (F : Drawing R U d w t L)

open Contact
open Contact.Drawing (positive middle vertical time)
variable {v : Place P.X} [Fintype ι] (tag : ι ↪ Fin (Fintype.card ι))

open Contact.Drawing (Pane Dissections)

def solve {X : Instance ι} (L : List (Place X)) (B r : ℚ) (w : ι → Bool) (d : Bool)
    (tag : ι ↪ Fin (Fintype.card ι)) (k b m cap : ℕ) :=
  (Pane.menu L (label B r w d tag L) k ((m+1)*b) cap m).solve (data X) (Pane.frame L)

theorem valid {X : Instance ι} (L : List (Place X)) (B r : ℚ) (w : ι → Bool) (d : Bool)
    (k b m cap : ℕ) : X.Valid (solve L B r w d tag k b m cap) := Menu.valid _ _ _

theorem Screen.as_segments {α : Type} [DecidableEq (Screen.Segment α)]
    (S : Screen α) (s : Finset α) :
    S.collection s = Payments.segments s S.pay := by
  unfold Screen.collection
  congr 1
  exact Subsingleton.elim _ _

include F
theorem Drawing.recover {k b m cap : ℕ} {γ : ℚ}
    (hd : 0 < P.d) (hg : 0 ≤ γ) (dis : Dissections k b m (γ/4))
    (hc : 1+((m+1)*b)*rate P.X.capacity P.d B ≤ cap) :
    (1-2*γ)*t.sum (data P.X).weight ≤ P.X.value (solve L B P.r w d tag k b m cap).tasks := by
  let S := screen P D B t
  refine Pane.recover_budget (δ := 2*γ) (γ := γ) (data P.X) L (label B P.r w d tag L)
    (win (label B P.r w d tag L)) Sum.inl S.pay t dis F.legal F.member
    (separated B P.r w d tag F.clock) Sum.inl_injective (fun _ _ => rfl)
    (fun p _ => S.self p) ?_ (by rw [← S.as_segments]; exact F.unique tag) ((Nat.le_add_right _ _).trans hc) ?_
  · have hh : (Payments.segments t S.pay).sum (Payments.cost t (data P.X).weight S.pay) ≤
        8 * t.sum (data P.X).weight := by
      rw [Payments.charges,mul_sum]
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (P.X.profit_nonneg _)
      exact_mod_cast (card_le_card inter_subset_right).trans ((S.few i).trans (by decide : 5 ≤ 8))
    have v := mul_le_mul_of_nonneg_left hh (show 0 ≤ γ/4 by positivity)
    exact v.trans (by apply le_of_eq; ring)
  · intro J hJ ws hw safe u hu touch
    rw [← S.as_segments] at hJ
    exact (F.walls hd hJ ws safe u hu touch).trans
      ((Nat.mul_le_mul_right _ hw).trans ((Nat.le_add_left _ _).trans hc))

end SAP.Joint
