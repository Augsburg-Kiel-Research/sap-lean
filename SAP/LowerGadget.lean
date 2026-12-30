/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerScaling
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# The storage instance of the four-query reduction

The input gives the rank of each occurrence in address order. Task labels
are zero-based. Cell labels start at 1 in the height formulas. Time starts
at 0 and stop times are exclusive. The calls to `raw` and `scaled` return
ordinary SAP instances, with no addresses prescribed.
-/

namespace SAP.Lower
open Finset

inductive Job (n m P : ℕ) where
  | upper | lower | upperComplement | lowerComplement
  | g (i : Fin n) | h (i : Fin n) | a (i : Fin n)
  | bar (i : Fin (n-1)) | startGuard (i : Fin (n-1)) | endGuard (i : Fin (n-1))
  | reward (k : Fin m) (i : Fin 3)
  | early (i : Fin P) | late (i : Fin P)
  deriving DecidableEq, Fintype

theorem job_count (n m P : ℕ) : Fintype.card (Job n m P) = 4+3*n+3*(n-1)+3*m+2*P := by
  rw [← Fintype.card_congr (Job.proxyTypeEquiv n m P)]
  simp
  omega

structure Gadget (n m P : ℕ) where
  rank : ℕ → ℕ
  D : ℕ
  positive : 0 < n
  four : n = 4*m
  large : 4 ≤ D
  copies : 7*(P*D) = 2*n
  first : ∀ i ∈ Icc 1 n, 1 ≤ rank i
  last : ∀ i ∈ Icc 1 n, rank i ≤ m

namespace Gadget

variable {n m P : ℕ} (G : Gadget n m P)

def anchor (n : ℕ) : ℚ := 100*(n : ℚ)^2

def lowerGuard (n i : ℕ) : ℚ := anchor n+gapWidth n (Icc (i+2) n)
def upperGuard (n i : ℕ) : ℚ := anchor n+gapWidth n (Icc 1 (i+1))

def height : Job n m P → ℚ
  | .upper | .lower => anchor n
  | .upperComplement | .lowerComplement => anchor n+gapWidth n (Icc 1 n)
  | .g i | .h i => initial n (i.val+1)
  | .a i => replacement n G.rank (i.val+1)
  | .bar _ => divider n
  | .startGuard i => lowerGuard n i
  | .endGuard i => upperGuard n i
  | .reward k _ => payHeight n (k.val+1)
  | .early _ | .late _ => G.D

def profit : Job n m P → ℚ
  | .upper => u*n
  | .lower => u*n+3
  | .upperComplement | .lowerComplement => v*n
  | .early _ => (G.D : ℚ)-1+slope*G.D/2
  | .late _ => -1+slope*G.D/2
  | _ => 1

def start : Job n m P → ℕ
  | .upper | .upperComplement => 0
  | .lower => 2*n
  | .lowerComplement => 4*n+m+1
  | .g i | .h i => 2*i.val+1
  | .a i => 2*n+i.val+1
  | .bar i | .startGuard i => 2*i.val+2
  | .endGuard i => 3*n+m+2+i.val
  | .reward k _ => 3*n+k.val+1
  | .early _ => 3*n+m
  | .late _ => 3*n+m+1

def stop : Job n m P → ℕ
  | .upper => 3*n+m+2
  | .upperComplement => 1
  | .lower | .lowerComplement => 4*n+m+2
  | .g i => 2*n+i.val+1
  | .h i => 3*n+G.rank (i.val+1)
  | .a _ | .reward _ _ => 3*n+m+1
  | .bar i | .endGuard i => 3*n+m+3+i.val
  | .startGuard i => 2*i.val+3
  | .early _ | .late _ => 3*n+m+2

theorem times (j : Job n m P) : start j < G.stop j ∧ G.stop j ≤ 4*n+m+2 := by
  have hn := G.positive
  cases j with
  | h i =>
      have hi := G.last (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
      simp only [start,stop]; omega
  | _ => simp only [start,stop]; omega

theorem widths_positive (j : Job n m P) : 0 < G.height j := by
  have hn := G.positive
  have hd := G.large
  have ha : 0 < anchor n := by unfold anchor; positivity
  obtain ⟨hdv,_,hz,_,hp,_⟩ := widths hn
  have hw (s : Finset ℕ) : 0 ≤ gapWidth n s := by
    have hu : 0 ≤ s.sum (initial n) :=
      sum_nonneg fun _ _ => by unfold initial; positivity
    unfold gapWidth
    positivity
  cases j with
  | a i =>
      exact replacement_pos hn ((G.last (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)).trans
        (by have := G.four; omega))
  | upperComplement | lowerComplement | startGuard _ | endGuard _ =>
      exact add_pos_of_pos_of_nonneg ha (hw _)
  | upper | lower => exact ha
  | bar _ => exact hdv
  | _ => simp only [height,initial,payHeight,base]; positivity

theorem profit_positive (j : Job n m P) : 0 < G.profit j := by
  obtain ⟨hu,hv,he,hl⟩ := positive_profits G.positive G.large
  cases j <;> simp only [profit] <;> first | assumption | linarith

include G in
theorem cap_positive : 0 < capacity n (Icc 1 n) := by
  have ha : 0 < anchor n := G.widths_positive .upper
  have hb : 0 < anchor n+gapWidth n (Icc 1 n) := G.widths_positive .upperComplement
  unfold capacity
  unfold anchor at ha hb
  linarith

def raw : SAP.Instance (Job n m P) where
  start j := start j
  stop j := G.stop j
  height := G.height
  valid j := Nat.cast_lt.mpr (G.times j).1
  pos := G.widths_positive
  capacity := capacity n (Icc 1 n)
  cap_pos := G.cap_positive
  profit := G.profit
  profit_nonneg j := (G.profit_positive j).le

theorem grid_anchor (n : ℕ) : OnGrid (heightScale n) (anchor n) := by
  have ha := OnGrid.nat (heightScale n) (100*n^2)
  push_cast at ha
  exact ha

theorem height_grid (j : Job n m P) : OnGrid (heightScale n) (G.height j) := by
  have hn := G.positive
  cases j with
  | upper | lower => exact grid_anchor n
  | upperComplement | lowerComplement | startGuard _ | endGuard _ =>
      exact (grid_anchor n).add (grid_width hn _)
  | g _ | h _ => exact grid_initial hn _
  | a i =>
      exact grid_replacement hn ((G.last (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)).trans
        (by have := G.four; omega))
  | bar _ => exact (grid_steps hn).2.2
  | reward _ _ => exact grid_reward hn _
  | early _ | late _ => exact OnGrid.nat _ _

theorem profit_grid (j : Job n m P) : OnGrid profitScale (G.profit j) := by
  obtain ⟨hu,hu',hv,he,hl⟩ := (grid_profits n G.D).mpr G.large
  cases j <;> simp only [profit] <;> first | assumption | exact ⟨profitScale,mul_one _⟩

include G in
theorem scale_pos : 0 < (heightScale n : ℚ) := by
  have hn := G.positive
  unfold heightScale
  positivity

def scaled : SAP.Instance (Job n m P) where
  start := G.raw.start
  stop := G.raw.stop
  height j := heightScale n * G.height j
  valid := G.raw.valid
  pos j := mul_pos G.scale_pos (G.widths_positive j)
  capacity := heightScale n * G.raw.capacity
  cap_pos := mul_pos G.scale_pos G.raw.cap_pos
  profit j := profitScale * G.profit j
  profit_nonneg j := mul_nonneg (by positivity) (G.profit_positive j).le

theorem integral (j : Job n m P) :
    (∃ h : ℕ, G.scaled.height j = h ∧ 0 < h) ∧
    (∃ p : ℕ, G.scaled.profit j = p ∧ 0 < p) ∧
    (∃ c : ℕ, G.scaled.capacity = c ∧ 0 < c ∧ c ≤ 2030000*n^6) := by
  obtain ⟨h,hh⟩ := G.height_grid j
  obtain ⟨p,hp⟩ := G.profit_grid j
  obtain ⟨c,hc⟩ := grid_capacity G.positive (Icc 1 n)
  change G.scaled.height j = h at hh
  change G.scaled.profit j = p at hp
  change G.scaled.capacity = c at hc
  have hp' : 0 < G.scaled.profit j := mul_pos (by norm_num [profitScale]) (G.profit_positive j)
  have hc' : G.scaled.capacity ≤ ↑(2030000*n^6 : ℕ) :=
    capacity_bound G.positive (by rw [Nat.card_Icc];omega) (fun _ hi => (mem_Icc.mp hi).2)
  exact ⟨⟨h,hh,Nat.cast_pos (α := ℚ) |>.mp (hh ▸ G.scaled.pos j)⟩,
    ⟨p,hp,Nat.cast_pos (α := ℚ) |>.mp (hp ▸ hp')⟩,
    ⟨c,hc,Nat.cast_pos (α := ℚ) |>.mp (hc ▸ G.scaled.cap_pos),
      Nat.cast_le (α := ℚ) |>.mp (hc ▸ hc')⟩⟩

end Gadget
end SAP.Lower
