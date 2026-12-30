/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerUGContract

@[expose] public section

/-! # Conversion from CSLib 3SAT to three-slot formulas -/

namespace SAP.Lower.Tape.UG
open OAI.UniqueGamesTheorem Cslib.Logic.PL

abbrev Lit := ℕ × Bool
abbrev Triple := Lit × Lit × Lit

def literal (p : Lit) : BinaryFormula.Literal := ⟨p.1,p.2⟩
def triple (t : Triple) : BinaryFormula.Clause :=
  #v[literal t.1,literal t.2.1,literal t.2.2]

def constant (b : Bool) : Triple := ((0,b),(0,b),(0,b))

/-- Repeat a literal to reach width three. An empty clause or an overlong
clause is rejecting in CSLib's version of the decision problem. -/
def convert (c : Clause ℕ) : List Triple :=
  let a := c.getD 0 (0,false)
  if 1 ≤ c.length ∧ c.length ≤ 3 then [(a,c.getD 1 a,c.getD 2 a)]
  else [constant true,constant false]

def formula (φ : CNF ℕ) : BinaryFormula.Formula := ⟨(φ.flatMap convert).map triple⟩

theorem lit_eval (σ : ℕ → Bool) (x : Lit) :
    (literal x).eval σ = Literal.eval σ x := by
  obtain ⟨n,b⟩ := x
  cases b <;> simp [BinaryFormula.Literal.eval,literal]

theorem triple_eval (σ : ℕ → Bool) (a b c : Lit) :
    (triple (a,b,c)).eval σ = ((Literal.eval σ a || Literal.eval σ b) || Literal.eval σ c) := by
  rw [←lit_eval,←lit_eval,←lit_eval]
  rfl

theorem invalid (σ : ℕ → Bool) :
    ¬∀ t ∈ [constant true,constant false], (triple t).eval σ = true := by
  simp [constant,triple_eval]

theorem convert_spec (σ : ℕ → Bool) (c : Clause ℕ) :
    (∀ t ∈ convert c, (triple t).eval σ = true) ↔ c.length ≤ 3 ∧ Clause.eval σ c = true := by
  by_cases h : 1 ≤ c.length ∧ c.length ≤ 3
  · rw [convert,ite_eq_left h]
    rcases c with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩
    · simp at h
    · simp [triple_eval]
    · simp [triple_eval,or_comm]
    · simp [triple_eval,or_assoc]
    · simp at h;omega
  · rw [convert,ite_eq_right h]
    simp only [invalid, false_iff,not_and]
    intro hc
    have hc' : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hc']

theorem formula_spec (φ : CNF ℕ) :
    (formula φ).Satisfiable ↔ φ ∈ Cslib.Complexity.ThreeSAT := by
  have he (σ : ℕ → Bool) :
      (∀ c ∈ (formula φ).clauses, c.eval σ = true) ↔
      (∀ c ∈ φ, c.length ≤ 3) ∧ CNF.eval σ φ = true := by
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro hh
      have hh' (c) (hc : c ∈ φ) := (convert_spec σ c).mp fun t ht =>
        hh (triple t) (List.mem_map.mpr ⟨t,List.mem_flatMap.mpr ⟨c,hc,ht⟩,rfl⟩)
      exact ⟨fun c hc => (hh' c hc).1,fun c hc => (hh' c hc).2⟩
    · rintro ⟨ha,hb⟩ w hw
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
      obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp ht
      exact (convert_spec σ c).mpr ⟨ha c hc,hb c hc⟩ t h
  simp only [BinaryFormula.Formula.Satisfiable,he,exists_and_left]
  rfl

end SAP.Lower.Tape.UG
