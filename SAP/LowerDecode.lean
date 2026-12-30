/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerQueries
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! # Decoding influences by a weighted vote

After choosing a label of maximum influence on the left, give each right
vertex the label with the largest mass of incoming votes. This deterministic
choice does at least as well as distributing mass according to influences.
-/

namespace SAP.Lower
open Finset
noncomputable section

structure Game (E U V L : Type) where
  left : E → U
  right : E → V
  perm : E → L ≃ L

namespace Game

variable {E U V L : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype L]
    [DecidableEq U] [DecidableEq V] [DecidableEq L] [Nonempty L]
    (G : Game E U V L) (w : E → ℝ)

def vote (a : U → L) (e : E) := G.perm e (a (G.left e))

def value (a : U → L) (c : V → L) :=
  ∑ e, if G.vote a e = c (G.right e) then w e else 0

def mass (u : U) := ∑ e with G.left e = u, w e

def tally (a : U → L) (v : V) (j : L) :=
  ∑ e with G.right e = v, if G.vote a e = j then w e else 0

omit [Fintype U] [Fintype L] [DecidableEq U] [Nonempty L] in
theorem value_tally (a : U → L) (c : V → L) :
    G.value w a c = ∑ v, G.tally w a v (c v) := by
  unfold value tally
  rw [← sum_fiberwise univ G.right]
  refine sum_congr rfl fun v _ => sum_congr rfl fun e he => ?_
  rw [(mem_filter.mp he).2]

omit [Fintype U] [DecidableEq U] [Nonempty L] in
theorem vote_sum (a : U → L) (J : V → L → ℝ) :
    (∑ e, w e * J (G.right e) (G.vote a e)) =
      ∑ v, ∑ j, G.tally w a v j * J v j := by
  unfold tally
  rw [← sum_fiberwise univ G.right]
  refine sum_congr rfl fun v _ => ?_
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun e he => by simp [(mem_filter.mp he).2,ite_mul]

omit [Fintype U] [DecidableEq U] in
theorem best_vote (hw : ∀ e, 0 ≤ w e) {K : ℝ} (a : U → L) (J : V → L → ℝ)
    (hj : ∀ v j, 0 ≤ J v j) (hs : ∀ v, ∑ j, J v j ≤ K) :
    ∃ c : V → L, (∑ e, w e * J (G.right e) (G.vote a e)) ≤ G.value w a c * K := by
  have hex : ∀ v, ∃ l, ∀ j, G.tally w a v j ≤ G.tally w a v l := by
    intro v
    obtain ⟨l,_,hl⟩ := exists_max_image univ (G.tally w a v) univ_nonempty
    exact ⟨l,fun j => hl j (mem_univ _)⟩
  choose c hc using hex
  refine ⟨c,?_⟩
  rw [G.vote_sum, G.value_tally,sum_mul]
  refine sum_le_sum fun v _ => ?_
  have hpos : 0 ≤ G.tally w a v (c v) := by
    exact sum_nonneg fun e _ => by split <;> simp [hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs v) hpos)
  rw [mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc v j) (hj v j)

omit [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L] [Nonempty L] in
theorem mass_sum : (∑ u, G.mass w u) = ∑ e, w e :=
  sum_fiberwise univ G.left w

theorem decoded_max {β K : ℝ} (hw : ∀ e, 0 ≤ w e) (hK : 0 ≤ K)
    (hno : ∀ a c, G.value w a c ≤ β)
    (I : U → L → ℝ) (J : V → L → ℝ)
    (hj : ∀ v j, 0 ≤ J v j) (hs : ∀ v, ∑ j, J v j ≤ K)
    (hi : ∀ u i, G.mass w u * I u i ≤
      ∑ e with G.left e = u, w e * J (G.right e) (G.perm e i)) :
    ∃ a : U → L, (∀ u i, I u i ≤ I u (a u)) ∧
      (∑ u, G.mass w u * I u (a u)) ≤ β*K := by
  have hex : ∀ u, ∃ l, ∀ j, I u j ≤ I u l := by
    intro u
    obtain ⟨l,_,hl⟩ := exists_max_image univ (I u) univ_nonempty
    exact ⟨l,fun j => hl j (mem_univ _)⟩
  choose a ha using hex
  obtain ⟨c,hc⟩ := G.best_vote w hw a J hj hs
  refine ⟨a,ha,le_trans ?_ (hc.trans (mul_le_mul_of_nonneg_right (hno a c) hK))⟩
  rw [← sum_fiberwise univ G.left (fun e => w e * J (G.right e) (G.vote a e))]
  refine sum_le_sum fun u _ => le_trans (hi u (a u)) (le_of_eq ?_)
  exact sum_congr rfl fun e he => by simp [vote,(mem_filter.mp he).2]

end Game
end
end SAP.Lower
