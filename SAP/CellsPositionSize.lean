/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionScores

@[expose] public section

/-! The integer range processed by the recursion is linear in the
total binary input size. No positive lower bound on a residual height
is needed. The number of cells per group and the number of shifts are
fixed independently of the input. -/
namespace SAP.Position.Layer
open Cells Finset
open Tiny (group shifts_pos)
open Tiny.Layer (Bits residual_level room Table)
open Quantitative.Cutoff (e η n σ)

theorem group_bound {b a : ℕ} {x y : ℚ} (ha : a ∈ range n)
    (hx : Bits b x) (hy : Bits b y) :
    (group a (bucket (x-y))).natAbs ≤ 3*b+3 := by
  obtain ⟨hl,hu⟩ := residual_level hx hy
  have hl' : -(2*(b:ℤ))-1 ≤ bucket (x-y) := by unfold bucket; omega
  have hu' : bucket (x-y) ≤ 3*b+1 := by unfold bucket; omega
  have hn : (0:ℤ) < n := by exact_mod_cast shifts_pos
  have ha' : (a:ℤ) < n := by exact_mod_cast mem_range.mp ha
  have h₁ : -(3*(b:ℤ)+3) ≤ group a (bucket (x-y)) := by
    apply (Int.le_ediv_iff_mul_le hn).mpr
    have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ n by omega)
      (show 0 ≤ 3*(b:ℤ)+2 by omega)
    rw [neg_mul,add_mul,mul_assoc]
    linarith only [this,ha',show -(3*(b:ℤ)+2) ≤ bucket (x-y)/306 by omega]
  have h₂ : group a (bucket (x-y)) < 3*(b:ℤ)+4 := by
    apply (Int.ediv_lt_iff_lt_mul hn).mpr
    exact lt_of_lt_of_le (by omega) (le_mul_of_one_le_right (by omega) (by omega))
  omega

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)

theorem span_size {b a : ℕ} (ha : a ∈ range n)
    (hc : Bits b X.capacity) (hh : ∀ i, Bits b (X.height i)) :
    span T a ≤ T.ids.length * (3*b+3) := by
  unfold span
  have h := List.sum_le_sum (l := T.ids) (fun i _ => group_bound ha hc (hh i))
  simpa only [List.map_const',List.sum_replicate_nat,room] using h

theorem ends_size (r : ℚ) (a : ℕ) (g : ℤ) :
    (ends r a g).length ≤ 2 * (256*306*n * (grid.n+1)) := by
  rw [ends,List.length_map,List.length_finRange]
  exact Position.size r a g

theorem menu_size (X : Instance ι) (r : ℚ) (a : ℕ) (g : ℤ) (A : Plan) (i : ι) :
    ((bundles r a g A X).choices i).length ≤ (2 * (256*306*n * (grid.n+1)))^2 := by
  apply (List.length_filter_le _ _).trans
  change ((ends r a g) ×ˢ (ends r a g)).length ≤ _
  rw [List.length_product,sq]
  exact Nat.mul_le_mul (ends_size _ _ _) (ends_size _ _ _)

theorem layer_vertices (r : ℚ) (a : ℕ) (g : ℤ) (A : Plan) (l u : ℕ) (H : Table ι) :
    let M := program T r a g l u H
    let N := (bundles r a g A X).network T M.network M.idle
    let q := 2 * (256*306*n * (grid.n+1))
    let v := T.ids.length * (2*grid.n+1)+1
    N.vertices.length ≤ v*(m+1)^q ∧
      ∀ i w, (N.edges i w).length ≤ v*(q^2+1) := by
  let B := bundles r a g A X
  let M := program T r a g l u H
  have hs : M.marks.length = T.ids.length * (2*grid.n+1) := by
    change (T.ids ×ˢ (List.finRange (2*grid.n+1))).length = _
    rw [List.length_product,List.length_finRange]
  obtain ⟨hm,hk⟩ := M.sizes (board T r a g A)
  obtain ⟨hv,he⟩ := B.sizes T M.network M.idle
  rw [hs] at hm hk
  refine ⟨hv.trans_le (Nat.mul_le_mul hm.le
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Position.size r a g))),?_⟩
  exact fun i w => (he i w).trans (Nat.mul_le_mul (hk i _) (Nat.add_le_add_right
    (menu_size X r a g A i) _))

end SAP.Position.Layer
