/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGap

@[expose] public section

/-!
# Widths of cells and the local profit inequality

Cell labels and ranks are positive integers in the construction. All the
inequalities below also permit a rank of zero. Widths are rational. The
slot constraints can equally be obtained from real placements.
-/

namespace SAP.Lower
open Finset

def delta (n : ℕ) : ℚ := 1/(100*(n : ℚ)^2)
def zeta (n : ℕ) : ℚ := delta n/(10*n)
def divider (n : ℕ) : ℚ := zeta n/(10*n)
def base (n : ℕ) : ℚ := 1+2*n*delta n
def initial (n i : ℕ) : ℚ := 1+i*delta n
def payHeight (n k : ℕ) : ℚ := base n+k*zeta n
def replacement (n : ℕ) (rank : ℕ → ℕ) (i : ℕ) : ℚ :=
  2*initial n i-payHeight n (rank i)

variable {n : ℕ}

theorem widths (hn : 0 < n) :
    0 < divider n ∧ (n : ℚ)*divider n = zeta n/10 ∧ 0 < zeta n ∧
    (n : ℚ)*zeta n = delta n/10 ∧ 0 < delta n ∧ (n : ℚ)^2*delta n = 1/100 := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hd : 0 < delta n := by unfold delta; positivity
  have hz : 0 < zeta n := by unfold zeta; positivity
  refine ⟨by unfold divider; positivity, ?_, hz, ?_, hd, ?_⟩
  · unfold divider; field_simp
  · unfold zeta; field_simp
  · unfold delta; field_simp

theorem initial_step (hn : 0 < n) {i j : ℕ} (h : i < j) :
    initial n i + delta n ≤ initial n j := by
  have hl : (i : ℚ)+1 ≤ j := by exact_mod_cast h
  unfold initial
  linarith [mul_le_mul_of_nonneg_right hl (widths hn).2.2.2.2.1.le]

theorem replacement_step {rank : ℕ → ℕ} (hn : 0 < n)
    {i j : ℕ} (h : i < j) (hj : rank j ≤ n) :
    replacement n rank i ≤ replacement n rank j := by
  obtain ⟨_,_,hz,he,hd,_⟩ := widths hn
  have hu := mul_le_mul_of_nonneg_right (show (rank j : ℚ) ≤ n by exact_mod_cast hj) hz.le
  have hl : 0 ≤ (rank i : ℚ)*zeta n := by positivity
  unfold replacement payHeight
  linarith [initial_step hn h]

/-- At each slot rounding each of the ordinary tasks to one unit cannot
overshoot a gap of `s` cells. The total shortfall comes from at most `n`
replacement tasks. -/
theorem round_count {s c : ℕ} {height : ℚ} (hn : 0 < n)
    (hshort : (c : ℚ) ≤ height + 3*(n : ℚ)^2*delta n)
    (hfit : height ≤ 2*s + 2*(n : ℚ)^2*delta n + n*divider n) :
    c ≤ 2*s := by
  obtain ⟨_,he,hz,hz',hd,hd'⟩ := widths hn
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hu := mul_le_mul_of_nonneg_right hn' hz.le
  have hu' := mul_le_mul_of_nonneg_right (show (1 : ℚ) ≤ (n : ℚ)^2 by nlinarith) hd.le
  by_contra! h
  have hh : (2 : ℚ)*s+1 ≤ c := by exact_mod_cast h
  linarith

/-- Slot data inside a single gap. `cells` is the consecutive interval
from `first` to `last`. `z` labels individual reward tasks. The assumptions
give counts at the four slots, at the rank cuts and immediately before the
first replacement in this gap. Widths at the first and last rank of the
counting argument are retained for the case of equality. -/
structure Gap (β : Type) (n D : ℕ) (rank : ℕ → ℕ) (r : β → ℕ) where
  cells : Finset ℕ
  g : Finset ℕ
  h : Finset ℕ
  a : Finset ℕ
  z : Finset β
  first : ℕ
  last : ℕ
  j : ℕ
  l : ℕ
  inside : ∀ i, i ∈ cells ↔ first ≤ i ∧ i ≤ last
  nonempty : cells.Nonempty
  bounded : cells.card ≤ n
  last_le : last ≤ n
  guardG : ∀ i ∈ g, first ≤ i
  guardH : ∀ i ∈ h, first ≤ i
  ranks : ∀ i ∈ cells ∪ a, rank i ≤ n
  slot₀ : g.card+h.card ≤ 2*cells.card
  slot₁ : a.card+h.card ≤ 2*cells.card
  slotR : a.card+z.card+j*D ≤ 2*cells.card
  slotT : (j+l)*D ≤ 2*cells.card
  prior : (g.filter fun i => first ≤ i).card + h.card +
    (a.filter fun i => i < first).card ≤ 2*cells.card
  clock : ∀ k, a.card+(h.card-before h rank k)+before z r k ≤ 2*cells.card
  width₀ : g.sum (initial n)+h.sum (initial n) ≤
    2*cells.sum (initial n)+(cells.card-1 : ℕ)*divider n
  widthR : a.sum (replacement n rank)+(∑ i ∈ z, payHeight n (r i)) + j*D ≤
    2*cells.sum (initial n)+(cells.card-1 : ℕ)*divider n

namespace Gap

variable {β : Type} {D : ℕ} {rank : ℕ → ℕ} {r : β → ℕ} (G : Gap β n D rank r)

include G in
theorem n_pos : 0 < n := (card_pos.mpr G.nonempty).trans_le G.bounded

theorem slack :
    0 ≤ ((G.cells.card-1 : ℕ) : ℚ)*divider n ∧
    ((G.cells.card-1 : ℕ) : ℚ)*divider n < zeta n ∧ zeta n < delta n ∧
    1+G.cells.card*((n : ℚ)*zeta n)+((G.cells.card-1 : ℕ) : ℚ)*divider n < base n := by
  obtain ⟨hd,he,hz,hz',hp,_⟩ := widths G.n_pos
  have hn : (1 : ℚ) ≤ n := by exact_mod_cast G.n_pos
  have hu := mul_le_mul_of_nonneg_right hn hz.le
  have hs : (G.cells.card : ℚ) ≤ n := by exact_mod_cast G.bounded
  have ha := mul_le_mul_of_nonneg_right
    (show ((G.cells.card-1 : ℕ) : ℚ) ≤ n by exact_mod_cast (Nat.sub_le _ _).trans G.bounded) hd.le
  have hb := mul_le_mul_of_nonneg_right hs (show 0 ≤ (n : ℚ)*zeta n by positivity)
  have hc := congrArg (fun x : ℚ => n*x) hz'
  have hu' := mul_le_mul_of_nonneg_right hn hp.le
  unfold base
  exact ⟨by positivity,by linarith,by linarith,by linarith⟩

theorem initial_exact (hc : G.g.card+G.h.card = 2*G.cells.card) :
    G.g = G.cells ∧ G.h = G.cells := by
  have hs (x) (hx : x ∈ G.cells) : initial n x ≤ initial n G.last := by
    have hu := (G.inside x).mp hx |>.2
    unfold initial
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (show (x : ℚ) ≤ G.last by exact_mod_cast hu) (widths G.n_pos).2.2.2.2.1.le) _
  have hout (y) (hy : G.first ≤ y) (hy' : y ∉ G.cells) :
      initial n G.last+delta n ≤ initial n y :=
    initial_step G.n_pos (lt_of_not_ge (fun h => hy' ((G.inside y).mpr ⟨hy,h⟩)))
  exact initial_labels hs (fun y hy => hout y (G.guardG y hy))
    (fun y hy => hout y (G.guardH y hy)) (widths G.n_pos).2.2.2.2.1
    (G.slack.2.1.trans G.slack.2.2.1) hc G.width₀

theorem replacement_exact (hg : G.g = G.cells) (hh : G.h = G.cells)
    (hc : G.a.card+G.z.card = 2*G.cells.card) :
    G.a.card = G.cells.card ∧ G.z.card = G.cells.card ∧
    G.cells.sum (replacement n rank) ≤ G.a.sum (replacement n rank) := by
  have hprior := G.prior
  rw [filter_true_of_mem G.guardG, hg, hh] at hprior
  have hl : G.last ∈ G.cells := by
    obtain ⟨x,hx⟩ := G.nonempty
    obtain ⟨hx₁,hx₂⟩ := (G.inside x).mp hx
    exact (G.inside _).mpr ⟨hx₁.trans hx₂,le_rfl⟩
  have hs (x) (hx : x ∈ G.cells) :
      replacement n rank x ≤ replacement n rank G.last := by
    rcases ((G.inside x).mp hx).2.eq_or_lt with he|hlt
    · rw [he]
    exact replacement_step G.n_pos hlt (G.ranks _ (mem_union_left _ hl))
  have ha (y) (hy : y ∈ G.a) (hy' : y ∉ G.cells) :
      replacement n rank G.last ≤ replacement n rank y := by
    have hfirst : G.first ≤ y := by
      by_contra! hlt
      have hp := card_pos.mpr
        (show (G.a.filter (fun i => i < G.first)).Nonempty from ⟨y,mem_filter.mpr ⟨hy,hlt⟩⟩)
      omega
    exact replacement_step G.n_pos (lt_of_not_ge (fun h => hy' ((G.inside y).mpr ⟨hfirst,h⟩)))
      (G.ranks _ (mem_union_right _ hy))
  obtain ⟨_,_,hz,_,hd,_⟩ := widths G.n_pos
  have hm : replacement n rank G.last ≤ 1 := by
    have hu := mul_le_mul_of_nonneg_right
      (show (G.last : ℚ) ≤ n by exact_mod_cast G.last_le) hd.le
    have hn' : 0 ≤ (rank G.last : ℚ)*zeta n := by positivity
    unfold replacement initial payHeight base
    linarith
  have hr (i) (hi : i ∈ G.cells) : (rank i : ℚ)*zeta n ≤ n*zeta n :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.ranks i (mem_union_left _ hi))) hz.le
  have hc' := G.slot₁
  rw [hh] at hc'
  refine replacement_labels (r := r) hs ha hm hz G.slack.1 hr G.slack.2.2.2 (by omega) hc ?_
  have hw := G.widthR
  have hsum : G.cells.sum (replacement n rank)+(∑ i ∈ G.cells, payHeight n (rank i)) =
      2*G.cells.sum (initial n) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => sub_add_cancel _ _
  change G.a.sum (replacement n rank)+(∑ i ∈ G.z, payHeight n (r i)) ≤
    G.cells.sum (replacement n rank)+(∑ i ∈ G.cells, payHeight n (rank i)) + _
  linarith [show 0 ≤ (G.j : ℚ)*D by positivity]

theorem rank_exact (hc₀ : G.g.card+G.h.card = 2*G.cells.card)
    (hc : G.a.card+G.z.card = 2*G.cells.card) :
    ∀ k, (G.z.filter fun i => r i = k).card = (G.cells.filter fun i => rank i = k).card := by
  obtain ⟨hg,hh⟩ := G.initial_exact hc₀
  obtain ⟨ha,hz,hs⟩ := G.replacement_exact hg hh hc
  have hpre (k : ℕ) : before G.z r k ≤ before G.cells rank k := by
    have hu := G.clock k
    rw [hh,ha] at hu
    omega
  refine rank_recovery (F := base n) (widths G.n_pos).2.2.1 G.slack.2.1 hz hpre ?_
  have hw := G.widthR
  have hsum : G.cells.sum (replacement n rank)+(∑ i ∈ G.cells, payHeight n (rank i)) =
      2*G.cells.sum (initial n) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => sub_add_cancel _ _
  change (∑ i ∈ G.z, payHeight n (r i)) ≤ (∑ i ∈ G.cells, payHeight n (rank i)) + _
  linarith [show 0 ≤ (G.j : ℚ)*D by positivity]

def count : ℕ := G.g.card+G.h.card+G.a.card+G.z.card

def designated : Finset β :=
  if G.j+G.l = 0 ∧ G.count = 4*G.cells.card then G.z else ∅

theorem designated_subset : G.designated ⊆ G.z := by
  unfold designated
  split
  · exact fun _ h => h
  · exact empty_subset _

theorem designated_empty (h : 0 < G.j+G.l) : G.designated = ∅ := by
  exact ite_eq_right fun e => (Nat.ne_of_gt h) e.1

theorem designated_rank (k : ℕ) :
    (G.designated.filter fun i => r i = k).card ≤ (G.cells.filter fun i => rank i = k).card := by
  unfold designated
  split
  · next h =>
      have h₀ := G.slot₀
      have hR := G.slotR
      unfold count at h
      exact (G.rank_exact (by omega) (by omega) k).le
  · simp

theorem designated_embedding :
    ∃ e : G.designated ↪ G.cells, ∀ i : G.designated, r i = rank (e i) := by
  by_cases h : G.j+G.l = 0 ∧ G.count = 4*G.cells.card
  · have hd : G.designated = G.z := ite_eq_left h
    rw [hd]
    have h₀ := G.slot₀
    have hR := G.slotR
    unfold count at h
    obtain ⟨e,he⟩ := match_ranks (G.rank_exact (by omega) (by omega))
    exact ⟨e.toEmbedding, he⟩
  · have hd : G.designated = ∅ := ite_eq_right h
    rw [hd]
    exact ⟨Function.Embedding.ofIsEmpty, fun i => False.elim (notMem_empty _ i.property)⟩

/-- Local volume and profit inequalities, with the subtraction moved to
the right to avoid truncation of natural-number differences. -/
theorem local_bound :
    (G.j+G.l)*D ≤ 2*G.cells.card ∧
    G.count+G.j*D ≤ 3*G.cells.card + (G.cells.card-1) + G.designated.card + (G.j+G.l) := by
  refine ⟨G.slotT, ?_⟩
  have h₀ := G.slot₀
  have hR := G.slotR
  have hp := card_pos.mpr G.nonempty
  unfold designated
  split
  · next h =>
      have hj : G.j = 0 := by omega
      rw [hj, zero_mul] at hR ⊢
      obtain ⟨hg,hh⟩ := G.initial_exact (by unfold count at h; omega)
      obtain ⟨_,hz,_⟩ := G.replacement_exact hg hh (by unfold count at h; omega)
      omega
  · next h =>
      unfold count at *
      by_cases hj : G.j = 0
      · rw [hj, zero_mul] at hR ⊢
        omega
      · omega

end Gap
end SAP.Lower
