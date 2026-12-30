/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerSource

@[expose] public section

/-! # Explicit input and output bounds for the game reduction -/

namespace SAP.Lower

/-- All data are integral. The bounds depend only on the number of tasks. -/
def Restricted {ι : Type} [Fintype ι] (X : SAP.Instance ι) :=
  let n := Fintype.card ι
  (∃ c : ℕ, X.capacity = c ∧ 0 < c ∧ c ≤ 2030000*n^6) ∧
  ∀ i, (∃ a b : ℕ, X.start i = a ∧ X.stop i = b ∧ a < b ∧ b ≤ 7*n) ∧
    (∃ h : ℕ, X.height i = h ∧ 0 < h ∧ h ≤ 2030000*n^6) ∧
    (∃ p : ℕ, X.profit i = p ∧ 0 < p ∧ p ≤ 11200000*n)

theorem Gadget.restricted {n m P : ℕ} (G : Gadget n m P) : Restricted G.scaled := by
  let L := Fintype.card (Job n m P)
  have hn : n ≤ L := G.sizes.2.2.1
  have hc : 2030000*n^6 ≤ 2030000*L^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
  obtain ⟨c,he,hp,hu⟩ := (G.integral .upper).2.2
  refine ⟨⟨c,he,hp,hu.trans hc⟩,?_⟩
  intro i
  obtain ⟨⟨h,hh,hh'⟩,⟨p,hp,hp'⟩,_⟩ := G.integral i
  obtain ⟨h₁,h₂⟩ := G.scaled_bounds i
  rw [hh] at h₁
  rw [hp] at h₂
  exact ⟨⟨Gadget.start i,G.stop i,rfl,rfl,(G.times i).1,
      (G.times i).2.trans (G.sizes.2.2.2.2.trans (Nat.mul_le_mul_left _ hn))⟩,
    ⟨h,hh,hh',(Nat.cast_le.mp h₁).trans hc⟩,
    ⟨p,hp,hp',(Nat.cast_le.mp h₂).trans (Nat.mul_le_mul_left _ hn)⟩⟩

namespace Game

def coefficient (l s k : ℕ) := 15 * (7*k*(8*(21^l * ((s*7)^l)^4)))^3

variable {e u v l : ℕ} (G : Table e u v l) (s k : ℕ)

theorem questions_le :
    G.nQuestions s ≤ 8*(21^l * ((s*7)^l)^4)*e^4 := by
  have h := G.list_size e s G.table_degree
  rw [Fintype.card_fin,Fintype.card_fin] at h
  unfold nQuestions
  rw [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ h).trans (by ring_nf;exact le_rfl)

variable [NeZero e] [NeZero s] [NeZero k]

/-- At fixed noise denominator, padding and alphabet, the number of tasks
is bounded by an explicit degree-twelve polynomial in the number of edges. -/
theorem task_count : Fintype.card (G.Task s k) ≤ coefficient l s k * e^12 := by
  have h := Nat.mul_le_mul_left (7*k) (G.questions_le s)
  have hh : G.nCells s k = (G.padded s k)^3 := by unfold nCells;ring
  refine (G.build s k).sizes.2.2.2.1.trans ?_
  rw [hh]
  refine (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left h 3)).trans ?_
  unfold coefficient
  exact le_of_eq (by ring)

theorem restricted : Restricted (G.storage s k) := (G.build s k).restricted

end Game
end SAP.Lower
