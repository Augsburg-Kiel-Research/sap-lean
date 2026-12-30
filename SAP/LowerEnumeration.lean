/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerEdges

@[expose] public section

/-! # Enumerating a finite experiment as a list of tests -/

namespace SAP.Lower.Enumeration
open Finset
noncomputable section

variable {Ω X : Type} [Fintype Ω] [Fintype X] (q : Ω → Fin 4 → X)

def code (x : X) := ((Fintype.equivFin X) x).val

def tests : Tests (Fintype.card (Ω × Fin 4)) (Fintype.card Ω) where
  point i := let z := (Fintype.equivFin (Ω × Fin 4)).symm i; code (q z.1 z.2)
  rank i := (Fintype.equivFin Ω) ((Fintype.equivFin (Ω × Fin 4)).symm i).1
  four k := by
    let e := Fintype.equivFin (Ω × Fin 4)
    let g := Fintype.equivFin Ω
    conv_rhs => rw [← Fintype.card_fin 4,← card_univ]
    refine card_bij (fun i _ => (e.symm i).2) (fun _ _ => mem_univ _) ?_ ?_
    · intro i hi j hj he
      exact e.symm.injective (Prod.ext (g.injective
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)) he)
    · intro j _
      refine ⟨e (g.symm k,j),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩ <;> simp [e,g]

def answer (x : X → ℚ) : Finset ℕ :=
  (univ.filter fun p => x p = 0).image code

theorem mem_answer (x : X → ℚ) (p : X) : code p ∈ answer x ↔ x p = 0 := by
  have hi : Function.Injective (code (X := X)) :=
    fun _ _ he => (Fintype.equivFin X).injective (Fin.ext he)
  simp [answer,hi.eq_iff]

def event (B : Ω → Prop) [DecidablePred B] :=
  univ.filter fun k => B ((Fintype.equivFin Ω).symm k)

theorem event_card (B : Ω → Prop) [DecidablePred B] :
    ((event B).card : ℚ) = ∑ r, if B r then 1 else 0 := by
  unfold event
  rw [card_filter,Nat.cast_sum]
  simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
    (Fintype.equivFin Ω).symm.sum_comp (fun r => if B r then (1:ℚ) else 0)

theorem opened_mean (x : X → ℚ) (hb : ∀ p, x p = 0 ∨ x p = 1)
    (hm : ∀ j, (∑ r, (1-x (q r j))) = t*Fintype.card Ω) :
    (((tests q).opened (answer x)).card : ℚ) = t*Fintype.card (Ω × Fin 4) := by
  have hh : ∀ p, ((if code p ∈ answer x then 1 else 0 : ℕ) : ℚ) = 1-x p := by
    intro p
    rcases hb p with h|h <;> simp [mem_answer,h]
  unfold Tests.opened
  rw [card_filter,Nat.cast_sum]
  let e := (Fintype.equivFin (Ω × Fin 4)).symm
  trans ∑ i, (1-x (q (e i).1 (e i).2))
  · exact sum_congr rfl fun i _ => hh (q (e i).1 (e i).2)
  unfold e
  rw [(Fintype.equivFin (Ω × Fin 4)).symm.sum_comp (fun p => 1-x (q p.1 p.2)),
    Fintype.sum_prod_type,sum_comm]
  simp only [hm,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  ring

theorem yes (x : X → ℚ) (hb : ∀ p, x p = 0 ∨ x p = 1)
    (hm : ∀ j, (∑ r, (1-x (q r j))) = t*Fintype.card Ω)
    (col : Ω → Column) (B N : Fin 4 → Ω → Prop) [∀ j, DecidablePred (B j)]
    [∀ j, DecidablePred (N j)]
    (hread : ∀ r j, ¬B j r → ¬N j r → x (q r j) = Column.bit (col r) j)
    {α θ ξ : ℚ} (hB : ∀ j, (∑ r, if B j r then (1:ℚ) else 0) ≤ α*Fintype.card Ω)
    (hN : ∀ j, (∑ r, if N j r then (1:ℚ) else 0) ≤ θ*Fintype.card Ω)
    (hx : α+θ ≤ ξ) : (tests q).Yes ξ := by
  let e := Fintype.equivFin (Ω × Fin 4)
  let g := Fintype.equivFin Ω
  refine (tests q).completeness (answer x) (fun k j => e (g.symm k,j))
    (by simp [tests,e,g]) (fun k => col (g.symm k)) (fun j => event (B j)) (fun j => event (N j))
    ?_ (opened_mean q x hb hm) (fun j => by rw [event_card]; exact hB j)
    (fun j => by rw [event_card]; exact hN j) hx
  intro k j hk hl hc
  simp only [event,mem_filter,mem_univ,true_and] at hk hl
  have he := (hread (g.symm k) j hk hl).trans hc
  simp [tests,e,mem_answer,he]

end
end SAP.Lower.Enumeration
