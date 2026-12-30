/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPosition

@[expose] public section

/-! Generate exactly the needed finite dyadic ramps from the input.
For each possible minimum residual, 7000 nearby exponents on either
side suffice for both position comparisons. -/
namespace SAP.Position
open Finset
open Tiny (level pow2)

theorem power_add (j l : ℤ) : pow2 (j+l) = pow2 j * pow2 l :=
  zpow_add₀ (by norm_num : (2:ℚ) ≠ 0) _ _

theorem unit_power (j : ℕ) : unit j * pow2 j = 1 := by
  rw [unit,one_div,inv_pow,pow2,zpow_natCast]
  exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))

theorem spacing {d : ℕ} {l x y : ℤ} (h : (d:ℤ)+3 ≤ l)
    (hx : x % l = y % l) (hlt : x < y) : 4*pow2 x ≤ unit d*pow2 y/2 := by
  have hp : 0 < l := by omega
  have hm := Int.emod_add_mul_ediv x l
  have hn := Int.emod_add_mul_ediv y l
  have he : l*(x/l) < l*(y/l) := by omega
  have hd : x/l+1 ≤ y/l := (lt_of_mul_lt_mul_left he hp.le)
  have he' := mul_le_mul_of_nonneg_left hd hp.le
  rw [mul_add,mul_one] at he'
  have hg := Tiny.mono.monotone (show x+3+d ≤ y by omega)
  rw [power_add,power_add,show pow2 3 = 8 by norm_num [pow2]] at hg
  have hv := mul_le_mul_of_nonneg_left hg (unit_pos d).le
  rw [← mul_assoc,mul_right_comm (unit d),unit_power,one_mul] at hv
  linarith

variable {ι : Type} [DecidableEq ι] (X : Instance ι) (ids : List ι)

def nearby : Finset ℤ :=
  ids.toFinset.biUnion fun i =>
    Icc (level (X.capacity-X.height i)-7000) (level (X.capacity-X.height i)+7000)

theorem nearby_size : (nearby X ids).card ≤ ids.length*14001 := by
  apply (card_biUnion_le).trans
  apply le_trans (b := ∑ _i ∈ ids.toFinset, 14001)
  · apply sum_le_sum
    intro i _
    rw [Int.card_Icc]
    omega
  · rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (List.toFinset_card_le ids)

def plan (edge : Bool) (d : ℕ) (l c : ℤ) (hd : d ≤ 6432) (hl : (d:ℤ)+3 ≤ l) : Plan where
  α := unit d
  pos := unit_pos _
  upper := (unit_anti (Nat.zero_le d)).trans (by norm_num [unit])
  scales := ((nearby X ids).filter fun j => j % l = c).image pow2
  positive p hp := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact Tiny.positive j
  apart p hp q hq h := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
    exact spacing hl ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
      (Tiny.mono.lt_iff_lt.mp h)
  edge := edge
  large := unit_anti hd

theorem contains (all : ∀ i, i ∈ ids) {P : Classes ι} (hX : P.X = X)
    {i : ι} (hi : i ∈ P.near) {j : ℤ}
    (h₁ : level (P.room i)-7000 ≤ j) (h₂ : j ≤ level (P.room i)+7000)
    (edge : Bool) (d : ℕ) (l c : ℤ) (hd : d ≤ 6432) (hl : (d:ℤ)+3 ≤ l) (hc : j % l = c) :
    pow2 j ∈ (plan X ids edge d l c hd hl).scales := by
  apply mem_image.mpr
  refine ⟨j,mem_filter.mpr ⟨?_,hc⟩,rfl⟩
  obtain ⟨k,_,hk⟩ := P.witness hi
  apply mem_biUnion.mpr
  refine ⟨k,List.mem_toFinset.mpr (all k),?_⟩
  rw [← hX]
  rw [← hk] at h₁ h₂
  exact mem_Icc.mpr ⟨h₁,h₂⟩

def awayPlan (edge : Bool) (c : Fin 4004) :=
  plan X ids edge 4000 4004 c.val (by decide) (by decide)

def extraPlan (edge : Bool) (c : Bool) :=
  plan X ids edge 6432 6440 (((if c then 3220 else 0)+6432:ℤ)%6440)
    (by decide) (by decide)

def plans : List Plan :=
  ([false,true] ×ˢ List.finRange 4004).map (fun p => awayPlan X ids p.1 p.2) ++
  ([false,true] ×ˢ [false,true]).map fun p => extraPlan X ids p.1 p.2

theorem plans_length : (plans X ids).length = 8012 := by
  rw [plans,List.length_append,List.length_map,List.length_map]
  rw [List.length_product,List.length_product,List.length_finRange]
  rfl

theorem away_mem (edge : Bool) (c : Fin 4004) : awayPlan X ids edge c ∈ plans X ids :=
  List.mem_append_left _ (List.mem_map.mpr ⟨(edge,c),List.mem_product.mpr
    ⟨by cases edge <;> simp,List.mem_finRange _⟩,rfl⟩)

theorem extra_mem (edge c : Bool) : extraPlan X ids edge c ∈ plans X ids :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(edge,c),List.mem_product.mpr
    ⟨by cases edge <;> simp,by cases c <;> simp⟩,rfl⟩)

end SAP.Position
