/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadData
public import SAP.CostBroadLocal
public import SAP.RuntimeTrimBits

@[expose] public section

/-! The stock in one entry consists of a subset of tasks and two coordinates per label. Each coordinate is either zero or a point of the input grid. -/
namespace SAP.Runtime.Low
open Quantitative Quantitative.Trim Quantitative.Trim.Broad Finset
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 220000
set_option maxRecDepth 4096
variable {Ω Γ : Type 1} {R A S W : Type} [Code R] [Code A] [Code S] [Code W]
    {e : Ω → R} {P : Ω → Book S W}
    {a b c d : ∀ x, (P x).σ} {l r : Ω → ℚ} {G : Ω → Broad.Grid}
    {Q : Ω → Broad.Cell} {j i : ∀ x, (P x).D.Label}
    {v : Ω → ℚ} {k : Ω → ℕ} {n : Ω → ℤ}
    {u w : ∀ x, (P x).Bundle}
    {f g z : ∀ x, (P x).Item}
    {F : ∀ x, (P x).Pages} {p q t : ∀ x, (P x).Batch}

open Turing.MultiTapeTM

namespace Book
variable (B : Book S W) (G : Broad.Grid)

def tabBound (D : Source) (G : Broad.Grid) :=
  D.ids.length * (2 * bits ((0:ℚ) :: G.points) + 1)

def stockBound (D : Source) (G : Broad.Grid) :=
  2*Greedy.setLimit D+1 + (2*tabBound D G+1 + tabBound D G)

def lineBound :=
  2*(2*B.stateSize+1+B.stateSize)+1 +
    (2*B.limit+1 + (2*stockBound B.D G+1 + Broad.budget B.D.Label))

def poolBound :=
  B.survey.states.length * B.survey.states.length * (Broad.budget B.D.Label + 1) *
    (2*B.lineBound G+1)

def pagesBound :=
  (G.points ×ˢ G.points).length * (2*(2*bits (G.points ×ˢ G.points)+1 + B.poolBound G)+1)

theorem tabBits (D : Source) (a : D.Label → ℚ) (ha : ∀ i, a i = 0 ∨ a i ∈ G.points) :
    bits (D.tab a) ≤ tabBound D G :=
  bits_map le_rfl fun i _ => bits_mem (List.mem_cons.mpr (ha i))

private theorem pair_cost {a b c d : ℕ} (h : a ≤ b) (g : c ≤ d) :
    2*a+1+c ≤ 2*b+1+d :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) g

theorem stockBits (D : Source) (s : Broad.Stock D.Label)
    (hs : ∀ i, (s.L i = 0 ∨ s.L i ∈ G.points) ∧ (s.R i = 0 ∨ s.R i ∈ G.points)) :
    bits (stock D s) ≤ stockBound D G := by
  have hh := Greedy.set_bits D s.jobs
  have hl := tabBits G D s.L (fun i => (hs i).1)
  have hr := tabBits G D s.R (fun i => (hs i).2)
  rw [stock,bits_pair,bits_pair,stockBound]
  exact pair_cost hh (pair_cost hl hr)

theorem lineBits {a b : B.σ} {l r : ℚ} {f : B.Item}
    (ha : a ∈ B.survey.states) (hb : b ∈ B.survey.states)
    (hp : B.survey.Path l r a b f.x) (hk : f.k ≤ Broad.budget B.D.Label)
    (hs : ∀ i, (f.S.L i = 0 ∨ f.S.L i ∈ G.points) ∧ (f.S.R i = 0 ∨ f.S.R i ∈ G.points)) :
    bits (B.line ((a,b),f)) ≤ B.lineBound G := by
  have hx := B.bound hp
  have h₁ := key_bits (T := B) ha
  have h₂ := key_bits (T := B) hb
  have h₃ := stockBits G B.D _ hs
  change bits ((B.key a,B.key b),B.path f.x,stock B.D f.S,f.k) ≤ _
  simp only [bits_pair,bits_nat,lineBound]
  exact pair_cost (pair_cost h₁ h₂) (pair_cost hx (pair_cost h₃ hk))

end Book

theorem HasBook.pagesBound (h : HasBook e P) (hg : HasGrid e G) :
    Bound e (fun x => (P x).pagesBound (G x)) := by
  have two {b : Ω → ℕ} (h : Bound e b) : Bound e (fun x => 2*b x+1) :=
    ((PolyBounded.const 2).mul h).add (.const 1)
  have he := hg.points
  have ht := h.data.num.bound.mul (two ((Runs.const (0:ℚ)).cons he).size)
  have hs := (two (Greedy.setLimit_run h.data).bound).add ((two ht).add ht)
  have hk := h.states.size
  have hv := h.budget.bound
  have hl := (two ((two hk).add hk)).add ((two h.limit).add ((two hs).add hv))
  have hn := (Scan.count h.states).bound
  have hp := ((hn.mul hn).mul (hv.add (.const 1))).mul (two hl)
  have hz := he.product he
  exact hz.count.bound.mul (two ((two hz.size).add hp))

end SAP.Runtime.Low
