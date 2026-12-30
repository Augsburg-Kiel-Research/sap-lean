/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerLocalYes

@[expose] public section

/-! # Adding the end tasks, dividers and guards to a partial packing -/

namespace SAP.Lower.Gadget
open Finset
variable {n m P : ℕ} (G : Gadget n m P) {j l : Job n m P}

theorem wall_ge {a b : ℕ} (ha : a ≤ b) (hb : b ≤ n) : wall n b ≤ wall n a := by
  rcases ha.eq_or_lt with rfl|ha'
  · exact le_rfl
  have hn := (Nat.zero_le a).trans_lt (ha'.trans_le hb)
  have hw := (gap_width_bound (cells := Icc (a+1) b) hn
    (by rw [Nat.card_Icc];omega) (fun _ hi => (mem_Icc.mp hi).2.trans hb)).1
  have hd := (widths hn).1
  rw [wall_distance ha' hb]
  unfold floorAt
  split <;> linarith

theorem floor_ge {a b : ℕ} (ha : a ≤ b) (hb : b ≤ n) : floorAt n b ≤ floorAt n a := by
  have hw := wall_ge ha hb
  by_cases hn : 0 < n
  · have hd := (widths hn).1
    unfold floorAt
    split_ifs <;> linarith
  · have he : a=b := by omega
    rw [he]

theorem bar_top (i : Fin (n-1)) : floorAt n (label i) = lowerGuard n i + divider n := by
  rw [floorAt,ite_eq_left (show label i < n by unfold label;omega)]
  rfl

theorem bar_edges (i : Fin (n-1)) :
    anchor n ≤ lowerGuard n i ∧ lowerGuard n i+divider n ≤ wall n 0 := by
  have hn : label i < n := by unfold label;omega
  have h₁ := wall_ge hn.le (le_refl n)
  rw [wall_n] at h₁
  refine ⟨h₁,?_⟩
  have hw := (gap_width_bound (cells := Icc 1 (label i)) (by omega : 0 < n)
    (by rw [Nat.card_Icc];omega) (fun _ hi => (mem_Icc.mp hi).2.trans hn.le)).1
  rw [wall_distance (show 0 < label i by unfold label;omega) hn.le,bar_top]
  exact le_add_of_nonneg_right hw

theorem ordered_bars {i k : Fin (n-1)} (h : i.val < k.val) :
    lowerGuard n k+divider n ≤ lowerGuard n i := by
  have hh : label i < label k := by unfold label;omega
  have hk : label k < n := by unfold label;omega
  have hw := (gap_width_bound (cells := Icc (label i+1) (label k)) (by omega : 0 < n)
    (by rw [Nat.card_Icc];omega) (fun _ hi => (mem_Icc.mp hi).2.trans hk.le)).1
  change _ ≤ wall n (label i)
  rw [wall_distance hh hk.le,bar_top]
  exact le_add_of_nonneg_right hw

def aux : Job n m P → ℚ
  | .upper => wall n 0
  | .lower | .upperComplement | .startGuard _ => 0
  | .lowerComplement => anchor n
  | .bar i => lowerGuard n i
  | .endGuard i => lowerGuard n i+divider n
  | _ => 0

theorem aux_bounds (hj : useful j = false) :
    0 ≤ aux j ∧ aux j+G.height j ≤ G.raw.capacity := by
  have ha : 0 < anchor n := G.widths_positive .upper
  have hw : 0 < wall n 0 := G.widths_positive .upperComplement
  have hc : G.raw.capacity = wall n 0+anchor n := by
    change 2*anchor n + gapWidth n (Icc 1 n) = anchor n+gapWidth n (Icc 1 n)+anchor n
    ring
  have hd := (widths G.positive).1
  cases j with
  | bar i | startGuard i | endGuard i =>
      obtain ⟨hl,hu⟩ := bar_edges i
      have he : lowerGuard n i+divider n+upperGuard n i = G.raw.capacity := guard_sum i
      simp only [aux,height]
      constructor <;> linarith
  | _ =>
      first | contradiction
            | (simp only [aux,height,show anchor n+gapWidth n (Icc 1 n) = wall n 0 from rfl]
               constructor <;> linarith)

theorem aux_sep (hj : useful j = false) (hl : useful l = false)
    (hne : j ≠ l) (ht : G.overlap j l) : G.separate j l (aux j) (aux l) := by
  have ha : 0 < anchor n := G.widths_positive .upper
  have hd := (widths G.positive).1
  have hw : anchor n ≤ wall n 0 := (wall_n n).symm.le.trans (wall_ge (Nat.zero_le _) le_rfl)
  have hn := G.positive
  have hbar (i : Fin (n-1)) := bar_edges i
  cases j <;> cases l <;>
    try first | contradiction | (simp only [overlap,start,stop] at ht; omega)
  all_goals simp only [separate,aux,height,zero_add,show anchor n+gapWidth n (Icc 1 n) = wall n 0 from rfl]
  all_goals try first | exact Or.inl le_rfl | exact Or.inr le_rfl | exact Or.inl hw | exact Or.inr hw
  all_goals try
    rename_i i
    obtain ⟨h₁,h₂⟩ := hbar i
    first | (left;linarith) | (right;linarith)
  all_goals
    rename_i i k
    simp only [overlap,start,stop] at ht
    rcases lt_trichotomy i.val k.val with h|h|h
    · have h₁ := ordered_bars h
      first | omega | (right;linarith)
    · have he : i=k := Fin.ext h
      subst k
      first | contradiction | omega | (left;linarith) | (right;linarith)
    · have h₁ := ordered_bars h
      first | omega | (left;linarith)

end SAP.Lower.Gadget
