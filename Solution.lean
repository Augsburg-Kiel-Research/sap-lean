/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.Machine
public import SAPUG
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Proofs of the two uniform storage allocation bounds

The proof modules supply the instance, its feasibility predicate and the
two algorithms for approximation and reduction. The bridge below unfolds
the binary machine bounds and uses CSLib's verifier characterization of NP.
-/

/- The binary encodings are adapted from IntBinary.lean and Rat.lean in
CSLib Frontier under Apache 2.0. Copyright (c) 2026 Samuel Schlesinger
and Christian Reitwiessner. The authors include Karn Seth. -/
namespace SAP.Palomar
open Cslib.Encoding

/-- Integers in binary sign-magnitude form: the bit `z < 0` followed by the binary digits of the
magnitude `z.natAbs`, least significant first. Zero is encoded as `[false]` only. -/
def encIntBin : ℤ ↪ List Bool :=
  ⟨fun z => decide (z < 0) :: encNat z.natAbs, fun z w h => by
    have sign := decide_eq_decide.mp (List.cons.inj h).1
    have mag := encNat.injective (List.cons.inj h).2
    cases z <;> cases w
    · exact congrArg Int.ofNat mag
    · exact ((not_lt_of_ge (Int.natCast_nonneg _)) (sign.mpr (Int.negSucc_lt_zero _))).elim
    · exact ((not_lt_of_ge (Int.natCast_nonneg _)) (sign.mp (Int.negSucc_lt_zero _))).elim
    · exact congrArg Int.negSucc (Nat.succ.inj mag)⟩

/-- Binary encoding of rational numerator-denominator pairs `(q.num, q.den)`. -/
abbrev encRatData : ℤ × ℕ ↪ List Bool :=
  encProd encIntBin encNat

/-- Binary encoding of rational numbers `ℚ` as `(q.num, q.den)`. -/
def encRat : ℚ ↪ List Bool where
  toFun q := encRatData (q.num, q.den)
  inj' _ _ h :=
    Rat.ext (congrArg Prod.fst (encRatData.injective h))
      (congrArg Prod.snd (encRatData.injective h))

/-- The four fields of a task, in order of start, stop, height and profit. -/
abbrev Record := ℚ × ℚ × ℚ × ℚ

/-- Capacity followed by the ordered list of tasks. -/
abbrev Input := ℚ × List Record

/-- One selection bit and one address per input record. -/
abbrev Output := List (Bool × ℚ)

/-- A decision instance consists of an input together with a rational profit threshold. -/
abbrev Query := Input × ℚ

/-- Binary input encoding with delimiters supplied by CSLib. -/
def inputCode : Input ↪ List Bool :=
  encProd encRat (encList (encProd encRat (encProd encRat (encProd encRat encRat))))

/-- Binary encoding of the selection and addresses in input order. -/
def outputCode : Output ↪ List Bool := encList (encProd encBool encRat)

/-- Binary encoding of the decision problem. -/
def queryCode : Query ↪ List Bool := encProd inputCode encRat

/-- A fixed deterministic multitape Turing machine computes the function
with polynomial time and space bounds in the length of the input code. -/
def PolyTime {α β : Type} (f : α → β) (E : α ↪ List Bool) (F : β ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, Cslib.PolynomiallyBounded t ∧ Cslib.PolynomiallyBounded s ∧
    Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength f E F t s

/-- Languages decided by a polynomial-time machine. -/
def P {α : Type} (E : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ d : α → Bool, PolyTime d E encBool ∧ ∀ x, x ∈ A ↔ d x = true}

/-- Languages accepted by a polynomial-time verifier with binary certificates
of a prescribed polynomial length. -/
def NP {α : Type} (E : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    PolyTime V (encProd E encBits) encBool ∧
      ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = p.eval (E a).length ∧ V (a,w) = true}

/-- The machine reads only the fields of each task. -/
def fields {ι : Type} (X : Instance ι) (i : ι) : Record :=
  (X.start i, X.stop i, X.height i, X.profit i)

/-- A single algorithm must handle every finite instance in every order.
It outputs rational addresses at the given capacity. Its profit times the
factor bounds the profit of every feasible selection. -/
def Approximation (ρ : ℝ) : Prop :=
  ∃ f : Input → Output, PolyTime f inputCode outputCode ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Instance ι) (ids : List ι),
      ids.Nodup → (∀ i, i ∈ ids) →
      ∃ (s : Finset ι) (y : ι → ℚ),
        f (X.capacity, ids.map (fields X)) = ids.map (fun i => (decide (i ∈ s), y i)) ∧
        X.Fits s (fun i => (y i : ℝ)) ∧
        ∀ t, X.Feasible t → (X.value t : ℝ) ≤ ρ * X.value s

/-- With n tasks the hard instances have at most 7n slots and polynomially
bounded positive integer heights, profits and capacity. -/
def Restricted {ι : Type} [Fintype ι] (X : Instance ι) : Prop :=
  let n := Fintype.card ι
  (∃ c : ℕ, X.capacity = c ∧ 0 < c ∧ c ≤ 2030000*n^6) ∧
  ∀ i, (∃ a b : ℕ, X.start i = a ∧ X.stop i = b ∧ a < b ∧ b ≤ 7*n) ∧
    (∃ h : ℕ, X.height i = h ∧ 0 < h ∧ h ≤ 2030000*n^6) ∧
    (∃ p : ℕ, X.profit i = p ∧ 0 < p ∧ p ≤ 11200000*n)

/-- The input lists every task once, preserving repeated records. -/
def Presents {ι : Type} (X : Instance ι) (r : Input) : Prop :=
  r.1 = X.capacity ∧ ∃ js : List ι, js.Nodup ∧ (∀ i, i ∈ js) ∧ r.2 = js.map (fields X)

/-- Some feasible selection earns strictly more than the scaled threshold. -/
def Yes (ρ : ℝ) (q : Query) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (X : Instance ι), Restricted X ∧ Presents X q.1 ∧
    ∃ z, X.Feasible z ∧ ρ*q.2 < X.value z

/-- Every feasible selection earns at most the threshold. -/
def No (q : Query) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (X : Instance ι), Restricted X ∧ Presents X q.1 ∧
    ∀ z, X.Feasible z → X.value z ≤ q.2

/-- The promises are disjoint. Each language in NP has a deterministic
polynomial-time many-one reduction to this pair of promises. -/
def NPHard (ρ : ℝ) : Prop :=
  (∀ q, Yes ρ q → No q → False) ∧
  ∀ (α : Type) (E : α ↪ List Bool) (A : Set α), A ∈ NP E →
    ∃ r : α → Query, PolyTime r E queryCode ∧
      (∀ a, a ∈ A → Yes ρ (r a)) ∧ (∀ a, a ∉ A → No (r a))

/-- On restricted inputs it suffices to choose a feasible set. The machine
need not produce addresses for this set. -/
def Selects (ρ : ℝ) : Prop :=
  ∃ g : Input → List Bool, PolyTime g inputCode (encList encBool) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Instance ι) (ids : List ι),
      Restricted X → ids.Nodup → (∀ i, i ∈ ids) →
      ∃ s : Finset ι, g (X.capacity, ids.map (fields X)) = ids.map (fun i => decide (i ∈ s)) ∧
        X.Feasible s ∧ ∀ t, X.Feasible t → (X.value t : ℝ) ≤ ρ * X.value s

private theorem P_eq {α : Type} (E : α ↪ List Bool) :
    P E = Cslib.Complexity.P E := by
  apply Set.ext
  intro A
  rw [Cslib.Complexity.mem_P]
  exact ⟨fun ⟨d,h,hA⟩ => ⟨d,⟨h⟩,hA⟩, fun ⟨d,h,hA⟩ => ⟨d,h.exists_bounds,hA⟩⟩

private theorem NP_eq {α : Type} (E : α ↪ List Bool) :
    NP E = Cslib.Complexity.NP E := by
  apply Set.ext
  intro A
  rw [Cslib.Complexity.mem_NP]
  exact ⟨fun ⟨p,V,h,hA⟩ => ⟨p,V,⟨h⟩,hA⟩, fun ⟨p,V,h,hA⟩ => ⟨p,V,h.exists_bounds,hA⟩⟩

/-- A deterministic polynomial-time approximation below three halves for
uniform storage allocation on binary rationals, at the original capacity. -/
theorem approximation : Approximation (3/2 - 1/2^128) := by
  obtain ⟨f,ht,hs⟩ := SAP.approximation
  exact ⟨f,ht.exists_bounds,hs⟩

/-- NP-hardness across the full half-open range of real factors. -/
theorem np_hard {ρ : ℝ} (hρ : 1 ≤ ρ) (hu : ρ < 1107412/1100819) : NPHard ρ := by
  refine ⟨fun q => SAP.Lower.Tape.real_disjoint (q := q) hρ, ?_⟩
  intro α E A hA
  rw [NP_eq] at hA
  obtain ⟨r,hr,hy,hn⟩ := SAP.Lower.np_hard hρ hu E A hA
  exact ⟨r,hr.exists_bounds,fun _ ha => hy ha,fun _ ha => hn ha⟩

/-- In particular, approximation within 168/167 is NP-hard. -/
theorem np_hard_168 : NPHard (168/167) := by
  exact np_hard (by norm_num) (by norm_num)

/-- Even a polynomial-time algorithm returning only the selected tasks on
the restricted integer inputs would imply equality of P and NP. -/
theorem inapproximability {ρ : ℝ} (hρ : 1 ≤ ρ) (hu : ρ < 1107412/1100819)
    (h : Selects ρ) : P encBits = NP encBits := by
  obtain ⟨g,ht,hs⟩ := h
  rw [P_eq, NP_eq]
  exact SAP.Lower.P_eq_NP_of_approx hρ hu (alg := g) hs ⟨ht⟩

end SAP.Palomar
