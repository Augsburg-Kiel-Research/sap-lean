/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerEndpoints

@[expose] public section

/-! # Forcing the addresses of fixed dividers in the constructed instance -/

namespace SAP.Lower.Gadget
open Finset

variable {n m P : ℕ} (G : Gadget n m P) {s : Finset (Job n m P)} {y : Job n m P → ℝ}

theorem split_width {a b k : ℕ} (ha : a ≤ k) (hb : k < b) :
    gapWidth n (Icc a b) = gapWidth n (Icc a k)+divider n+gapWidth n (Icc (k+1) b) := by
  have he : Icc a b = Icc a k ∪ Icc (k+1) b := by
    ext x; simp only [mem_union,mem_Icc]; omega
  have hd : Disjoint (Icc a k) (Icc (k+1) b) :=
    disjoint_left.mpr fun _ h h' => by
      have := mem_Icc.mp h
      have := mem_Icc.mp h'
      omega
  have hc : ((Icc a b).card-1 : ℕ) =
      ((Icc a k).card-1 : ℕ)+1+((Icc (k+1) b).card-1 : ℕ) := by
    simp only [Nat.card_Icc]; omega
  unfold gapWidth
  rw [hc,he,sum_union hd]
  push_cast
  ring

theorem guard_sum (i : Fin (n-1)) :
    lowerGuard n i + divider n + upperGuard n i = capacity n (Icc 1 n) := by
  unfold lowerGuard upperGuard anchor capacity
  rw [split_width (a := 1) (b := n) (k := i.val+1) (by omega) (by omega)]
  ring

theorem narrow (hn : 0 < n) : gapWidth n (Icc 1 n) < anchor n := by
  have hw := (gap_width_bound (cells := Icc 1 n) hn
    (by rw [Nat.card_Icc]; omega) (fun _ hi => (mem_Icc.mp hi).2)).2
  rw [show (Icc 1 n).card = n by rw [Nat.card_Icc];omega] at hw
  obtain ⟨_,he,hz,hz',hd,hd'⟩ := widths hn
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hu := mul_le_mul_of_nonneg_right hn' hz.le
  have hu' := mul_le_mul_of_nonneg_right (show (1 : ℚ) ≤ (n : ℚ)^2 by nlinarith) hd.le
  unfold anchor
  nlinarith

theorem height_bound (j : Job n m P) : G.height j ≤ G.raw.capacity := by
  have hn := G.positive
  have ha : 0 < anchor n := G.widths_positive .upper
  have hw := (gap_width_bound (cells := Icc 1 n) hn
    (by rw [Nat.card_Icc];omega) (fun _ hi => (mem_Icc.mp hi).2)).1
  have hb : (n : ℚ) ≤ anchor n := by
    have hu : (1 : ℚ) ≤ n := by exact_mod_cast hn
    unfold anchor
    nlinarith
  have hc : G.raw.capacity = 2*anchor n + gapWidth n (Icc 1 n) := rfl
  have h₁ : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have h₂ : (G.D : ℚ) ≤ n := by exact_mod_cast G.sizes.2.1
  obtain ⟨hdv,he,hz,hz',hd,hd'⟩ := widths hn
  have hnδ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (n : ℚ)*delta n by positivity)
  have hnζ := mul_le_mul_of_nonneg_right h₁ hz.le
  have hd'₁ := mul_le_mul_of_nonneg_right h₁ hd.le
  have hinit (i : Fin n) : initial n (i.val+1) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right
      (show ((i.val+1 : ℕ) : ℚ) ≤ n by exact_mod_cast i.isLt) hd.le
    unfold initial
    linarith
  have hm := G.four
  have h₃ : (4 : ℚ) ≤ G.D := by exact_mod_cast G.large
  cases j with
  | upper | lower | upperComplement | lowerComplement | early _ | late _ =>
      simp only [height]; linarith
  | g i | h i => exact (hinit i).trans (by linarith)
  | a i =>
      have hp : 0 < payHeight n (G.rank (i.val+1)) := by unfold payHeight base; positivity
      simp only [height,replacement]
      linarith [hinit i]
  | bar i =>
      have h := mul_le_mul_of_nonneg_right h₁ hdv.le
      simp only [height]; linarith
  | startGuard i | endGuard i =>
      have hlow : 0 < lowerGuard n i := G.widths_positive (.startGuard i)
      have hupp : 0 < upperGuard n i := G.widths_positive (.endGuard i)
      have h : lowerGuard n i + divider n + upperGuard n i = G.raw.capacity := guard_sum i
      simp only [height]; linarith
  | reward k i =>
      have hk := mul_le_mul_of_nonneg_right
        (show ((k.val+1 : ℕ) : ℚ) ≤ n by exact_mod_cast (show k.val+1 ≤ n by omega)) hz.le
      simp only [height,payHeight,base]
      linarith

theorem scaled_bounds (j : Job n m P) :
    G.scaled.height j ≤ ↑(2030000*n^6 : ℕ) ∧ G.scaled.profit j ≤ ↑(11200000*n : ℕ) := by
  refine ⟨(mul_le_mul_of_nonneg_left (G.height_bound j) G.scale_pos.le).trans ?_,G.profit_bound j⟩
  exact capacity_bound G.positive (by rw [Nat.card_Icc];omega) (fun _ hi => (mem_Icc.mp hi).2)

theorem together {i j : Job n m P} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (hl : start i < G.stop j) (hr : start j < G.stop i) : Together G.raw s i j :=
  ⟨hi,hj,hne,Nat.cast_lt.mpr hl,Nat.cast_lt.mpr hr⟩

theorem frame (h : G.raw.Fits s y) (hu : Job.upper ∈ s) (hl : Job.lower ∈ s)
    (huc : Job.upperComplement ∈ s) (hlc : Job.lowerComplement ∈ s) :
    ∃ z, Frame G.raw s z .lower .upper := by
  have hn := G.positive
  have h₁ := G.together hu huc (by simp) (by simp [start,stop]) (by simp [start,stop])
  have h₂ := G.together hl hlc (by simp)
    (by simp only [start,stop];omega) (by simp only [start,stop];omega)
  have h₃ := G.together hu hl (by simp)
    (by simp only [start,stop];omega) (by simp only [start,stop];omega)
  have he : anchor n+(anchor n+gapWidth n (Icc 1 n)) = capacity n (Icc 1 n) := by
    unfold anchor capacity; ring
  obtain ⟨z,hz,hb,ht,_⟩ := orient h h₁ h₂ h₃ he he
  exact ⟨z,hz,hb,ht⟩

def Fixed (s : Finset (Job n m P)) (i : Fin (n-1)) : Prop :=
  Job.bar i ∈ s ∧ Job.startGuard i ∈ s ∧ Job.endGuard i ∈ s

theorem guard_sizes (i : Fin (n-1)) :
    G.raw.capacity - G.raw.height .lower - G.raw.height .upper < G.raw.height (.startGuard i) ∧
    G.raw.capacity - G.raw.height .lower - G.raw.height .upper < G.raw.height (.endGuard i) := by
  have hn := G.positive
  have hs := (gap_width_bound (cells := Icc (i.val+2) n) hn (by rw [Nat.card_Icc];omega)
    (fun _ hi => (mem_Icc.mp hi).2)).1
  have ht := (gap_width_bound (cells := Icc 1 (i.val+1)) hn (by rw [Nat.card_Icc];omega)
    (fun _ hi => (mem_Icc.mp hi).2.trans (by omega))).1
  have he : G.raw.capacity - G.raw.height .lower - G.raw.height .upper =
      gapWidth n (Icc 1 n) := by
    change 2*anchor n + gapWidth n (Icc 1 n) - anchor n - anchor n = _
    ring
  rw [he]
  exact ⟨(narrow hn).trans_le (le_add_of_nonneg_right hs),
    (narrow hn).trans_le (le_add_of_nonneg_right ht)⟩

theorem bar_fixed (h : Frame G.raw s y .lower .upper) (hu : Job.upper ∈ s)
    (hl : Job.lower ∈ s) {i : Fin (n-1)} (hf : Fixed s i) : y (.bar i) = lowerGuard n i := by
  obtain ⟨hb,ha,hc⟩ := hf
  have h₁ := G.together hl hb (by simp)
    (by simp only [start,stop];omega) (by simp only [start,stop];omega)
  have h₂ := G.together hu hb (by simp)
    (by simp only [start,stop];omega) (by simp only [start,stop];omega)
  have h₃ := G.together hu ha (by simp)
    (by simp only [start,stop];omega) (by simp only [start,stop];omega)
  have h₄ := G.together ha hb (by simp)
    (by simp only [start,stop];omega) (by simp only [start,stop];omega)
  have h₅ := G.together hl hc (by simp)
    (by simp only [start,stop];omega) (by simp only [start,stop];omega)
  have h₆ := G.together hc hb (by simp)
    (by simp only [start,stop];omega) (by simp only [start,stop];omega)
  exact (h.fixed_divider h₁ h₂ h₃ h₄ h₅ h₆ (G.guard_sizes i).1 (G.guard_sizes i).2
    (guard_sum i)).1

end SAP.Lower.Gadget
