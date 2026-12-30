/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsJointSize
public import SAP.Benchmark

@[expose] public section

/-!
# Algorithm for the first score of the SAP bound

All prices, explicit addresses, and cell permissions are chosen by the
algorithm. The comparison packing and its fractional assignment occur
only in the proof. A single list of outputs covers every retained
comparison for the given cutoff.
-/
namespace SAP.Quantitative.Cutoff
open Slit Cells

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)

def board : Board X (Fintype.card ι) (m X k) where
  T := Board.clock X ids hn all
  grid := positions X k ids
  permit i _ := decide (limitHeight X k ≤ X.height i)
  lo c := side X k + c.val * v X k
  width _ := v X k

omit [DecidableEq ι] in
theorem board_bounds : (board X k ids hn all).Bounds := by
  obtain ⟨p,_,_⟩ := trial k X.cap_pos
  obtain ⟨hb,ht,hs⟩ := edges p.margin p.width p.fill
  exact ⟨fun _ => p.width,hb,ht,hs⟩

def firstOutputs : List (Answer ι) :=
  (board X k ids hn all).outputs (board_bounds X k ids hn all) η
    (trial k X.cap_pos).1.positive (trial k X.cap_pos).1.small

theorem first_valid (a : Answer ι) (ha : a ∈ firstOutputs X k ids hn all) : X.Valid a :=
  (board X k ids hn all).outputs_valid _ _ _ _ a ha

theorem first_solve (a : Answer ι) (x : ι → Fin (m X k) → ℚ)
    (h : Benchmark X k ids a x) :
    ∃ b ∈ firstOutputs X k ids hn all,
      X.value a.tasks + (1-11*η)*fractionalValue X x ≤ X.value b.tasks := by
  let B := board X k ids hn all
  have ha : Explicit.Allowed X B.grid B.permit B.T.ids a := by
    refine ⟨h.valid,?_⟩
    intro i hi
    exact ⟨B.T.all i,(h.explicit i hi).2,decide_eq_true (h.explicit i hi).1⟩
  exact B.solve (board_bounds X k ids hn all) η (trial k X.cap_pos).1.positive
    (trial k X.cap_pos).1.small a x ha h.assignment h.clear

theorem first_score (s : Finset ι) (h : Retained X k s) (hs : X.Feasible s)
    (hp : 0 < X.value s) :
    Covers X s (firstOutputs X k ids hn all) ((classes X k s).mass hp).A :=
  first_covered X k s h hs hp ids all _ (first_solve X k ids hn all)

theorem first_length : (firstOutputs X k ids hn all).length ≤ Fintype.card ι+1 :=
  (board X k ids hn all).outputs_bound _ _ _ _

def menuBound (k n : ℕ) :=
  (columns 1 (D k) (slit k) (band k)+1) * (n+1)^(count 1 (D k))

def vertexBound (k n : ℕ) :=
  (n+1)*(1+n*(menuBound k n+1))^(count 1 (D k))

theorem first_vertices :
    (board X k ids hn all).graph.vertices.length ≤ vertexBound k ids.length := by
  let B := board X k ids hn all
  have hp := (trial k X.cap_pos).1
  have big (i : ι) (_ : i ∈ ids) (b : ℚ) (hy : B.permit i b) :
      X.capacity ≤ q X k * X.height i :=
    hp.count.trans (mul_le_mul_of_nonneg_left (of_decide_eq_true hy) (Nat.cast_nonneg _))
  apply (B.vertices_bound ids hn (q X k) rfl big).trans
  rw [(counts X k).1]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (polynomial_menu X k ids) 1)) _) _)

theorem first_arcs (i : ι) (y : (board X k ids hn all).Vertex) :
    ((board X k ids hn all).graph.edges i y).length ≤
      vertexBound k ids.length * (menuBound k ids.length + 1) :=
  ((board X k ids hn all).edges_bound i y).trans
    (Nat.mul_le_mul (first_vertices X k ids hn all) (Nat.add_le_add_right (polynomial_menu X k ids) _))

def stateBound (k n : ℕ) :=
  let c := columns 1 (D k) (slit k) (band k)
  let N := 2+n+n+c
  vertexBound k n * ((2*(⌈1/η⌉₊*N))^(2*⌈16/η^2⌉₊) * 2 * (N+1))^c + 1

theorem first_states (i : ι) :
    let B := board X k ids hn all
    let C := B.config (board_bounds X k ids hn all) η
      (trial k X.cap_pos).1.positive (trial k X.cap_pos).1.small
    (Graph.states (C.guess i) B.graph).length ≤ stateBound k ids.length := by
  let B := board X k ids hn all
  have he : Fintype.card ι = ids.length := by
    have hu : ids.toFinset = Finset.univ := by ext; simp [all]
    rw [← Finset.card_univ,← hu,List.toFinset_card_of_nodup hn]
  apply le_trans (B.states_bound _)
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul (first_vertices X k ids hn all)
  simp only [Fixed.Config.guess,Board.config,he,(counts X k).2,le_refl]

end SAP.Quantitative.Cutoff
