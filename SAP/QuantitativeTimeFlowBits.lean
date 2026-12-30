/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowTable

@[expose] public section

/-! Polynomial bounds for partial routes and their task coordinates. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {F : Ω → Flow A}
    {i j : ∀ x, (F x).E}
    {s t : ∀ x, Option (F x).E} {n : Ω → ℤ}
    {l : ∀ x, List (F x).E} {v : ∀ x, (F x).Sol}
    {b : ∀ x, Option (F x).Sol} {g : ∀ x, (F x).Table}

namespace Flow
variable (P : Flow A)

abbrev Compact (b : ℕ) (g : P.Table) : Prop :=
  ∀ s t, ∀ v ∈ g s t, v.route.length ≤ P.m ∧ ∀ i, bits (v.body.addr i) ≤ b

def solLimit (b n : ℕ) :=
  2 * (n * (2 * bits (P.L.edges.map P.key) + 1)) + 1 +
    P.D.ids.length * (2 * (3 + b) + 1)

def keyLimit := bits (P.pairs.map P.pairKey)

def rowLimit (b : ℕ) := P.pairs.length *
  (2 * (2 * P.keyLimit + 1 + 1 * (2 * P.solLimit b P.m + 1)) + 1)

theorem sol_bits (v : P.Sol) (b n : ℕ) (hn : v.route.length ≤ n)
    (hb : ∀ i, bits (v.body.addr i) ≤ b) : bits (P.sol v) ≤ P.solLimit b n := by
  rw [sol,bits_pair,solLimit]
  refine Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (bits_map hn ?_)) _) ?_
  · exact fun i _ => bits_mem (List.mem_map_of_mem (P.L.all i))
  · unfold Source.answer Source.tab
    apply bits_map le_rfl
    intro i _
    rw [bits_pair]
    exact Nat.add_le_add (by cases decide (i ∈ v.body.tasks) <;> decide) (hb i)

omit [Code A] in
theorem pair_mem (v : Layers.Key P.E) : v ∈ P.pairs := by
  have ha (a : Option P.E) : a ∈ none :: P.L.edges.map some := by
    cases a <;> simp [P.L.all]
  exact List.mem_product.mpr ⟨ha _,ha _⟩

theorem key_bits (v : Layers.Key P.E) : bits (P.pairKey v) ≤ P.keyLimit :=
  bits_mem (List.mem_map_of_mem (P.pair_mem v))

theorem row_bits (b : ℕ) (g : P.Table) (hg : P.Compact b g) :
    bits (P.row g) ≤ P.rowLimit b := by
  apply bits_map le_rfl
  intro v _
  rw [bits_pair]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (P.key_bits v)) _) ?_
  apply bits_map (by cases g v.1 v.2 <;> simp)
  intro x hx
  obtain ⟨hn,hb⟩ := hg v.1 v.2 x (Option.mem_toList.mp hx)
  exact P.sol_bits _ _ _ hn hb

theorem addr_bits (v : P.Sol) (i : P.D.Label) :
    bits (v.body.addr i) ≤ bits (P.sol v) := by
  have hm : (decide (i ∈ v.body.tasks),v.body.addr i) ∈ P.D.answer v.body :=
    List.mem_map_of_mem (P.D.all i)
  have he := bits_mem hm
  rw [sol,bits_pair]
  rw [bits_pair] at he
  omega

omit [Code A] in
theorem route_bound {l : List ℤ} {g : P.Table} (hg : P.L.Safe l g)
    {s t : Option P.E} {v : P.Sol} (hv : v ∈ g s t) : v.route.length ≤ P.m := by
  have h := (hg s t _ hv).chain.length
  have ht : P.L.stop t ≤ P.m := by
    cases t with
    | none => exact le_rfl
    | some j => exact (P.L.time j).isLt.le
  omega

theorem compact_of_safe {l : List ℤ} {g : P.Table} (hg : P.L.Safe l g) :
    P.Compact (bits (P.row g)) g := by
  intro s t v hv
  refine ⟨P.route_bound hg hv,?_⟩
  have hm : (P.pairKey (s,t), P.someSol (g s t)) ∈ P.row g :=
    List.mem_map_of_mem (P.pair_mem (s,t))
  have hs : P.sol v ∈ P.someSol (g s t) := List.mem_map_of_mem (Option.mem_toList.mpr hv)
  have hp := bits_mem hm
  rw [bits_pair] at hp
  exact fun i => (P.addr_bits v i).trans ((bits_mem hs).trans (by omega))

end Flow

open Turing.MultiTapeTM

theorem HasFlow.solLimit (h : HasFlow e F) {b n : Ω → ℕ} (hb : Bound e b) (hn : Bound e n) :
    Bound e (fun x => (F x).solLimit (b x) (n x)) := by
  have hh := hn.mul (((PolyBounded.const 2).mul h.nodes.size).add (.const 1))
  exact (((PolyBounded.const 2).mul hh).add (.const 1)).add (h.timed.data.num.bound.mul
    (((PolyBounded.const 2).mul ((PolyBounded.const 3).add hb)).add (.const 1)))

theorem HasFlow.rowLimit (h : HasFlow e F) {b : Ω → ℕ} (hb : Bound e b) :
    Bound e (fun x => (F x).rowLimit (b x)) := by
  have hh := h.solLimit hb h.timed.times.bound
  have hk := ((PolyBounded.const 2).mul h.keys.size).add (.const 1)
  have hl := hk.add ((PolyBounded.const 1).mul (((PolyBounded.const 2).mul hh).add (.const 1)))
  exact (Scan.count h.keys).bound.mul (((PolyBounded.const 2).mul hl).add (.const 1))

end Low

end SAP.Runtime
