/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedCompare
public import SAP.CellsHigh
public import SAP.QuantitativeTransport

@[expose] public section

/-!
# Algorithm for the mixed comparison

Enumerate the common scale shift. Every other choice, including the
large labels, their row assignments, addresses, minimizing slots and
the accepted small tasks, is made by the level recursion.
-/
namespace SAP.Mixed
open Finset Tiny
open Quantitative.Cutoff (e n)

theorem shift {ι : Type} (P : Classes ι) (rows : Answer ι) :
    ∃ a ∈ range n, (1-e)*P.X.value (tiny P rows) ≤ P.X.value (retained P rows a) := by
  let lost (a : ℕ) := ∑ i ∈ tiny P rows,
    if omitted (level (z P rows i)) = a then P.X.profit i else 0
  have avg : ∑ a ∈ range n, lost a ≤ ∑ _a ∈ range n, e*P.X.value (tiny P rows) := by
    unfold lost
    rw [sum_comm,sum_const,card_range,nsmul_eq_mul,←mul_assoc,
      show (n:ℚ)*e = 1 from trial.unit,one_mul]
    exact le_of_eq (sum_congr rfl fun i _ => sum_ite_eq_of_mem _ _ _ (omitted_mem _))
  obtain ⟨a,ha,hl⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr shifts_pos.ne') avg
  have sum : lost a + P.X.value (retained P rows a) = P.X.value (tiny P rows) := by
    unfold lost retained Instance.value
    rw [← sum_filter]
    exact sum_filter_add_sum_filter_not _ _ _
  exact ⟨a,ha,by linarith⟩

end SAP.Mixed

namespace SAP.Quantitative.Cutoff
open Cells Finset Mixed

variable {ι : Type} [Fintype ι] [LinearOrder ι] (X : Instance ι) (k : ℕ)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)

def mixedOutputs : List (Answer ι) :=
  let T := Board.clock X ids hn all
  let C := Menu.controls T (radius X k) (radius_nonneg X k)
  (List.range n).map fun a => C.solve T (radius_small X k).le a

theorem mixed_length : (mixedOutputs X k ids hn all).length = n := by
  rw [mixedOutputs,List.length_map,List.length_range]

theorem mixed_valid (a : Answer ι) (ha : a ∈ mixedOutputs X k ids hn all) : X.Valid a := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact Controls.solve_valid _ _ _ b

variable (s : Finset ι) (h : Retained X k s) {y : ι → ℝ} (hy : X.Fits s y)
    {D : ι → Bool} (hd : Position.Sides (classes X k s) y D)

include h hy hd

theorem mixed_solve :
    ∃ b ∈ mixedOutputs X k ids hn all,
      X.value (classes X k s).H + X.value (pushed X k s y).tasks +
        (1-8*e)*X.value (tiny (classes X k s) (pushed X k s y)) ≤ X.value b.tasks := by
  let P := classes X k s
  let rows := pushed X k s y
  let T := Board.clock X ids hn all
  let C := Menu.controls T (radius X k) (radius_nonneg X k)
  obtain ⟨a,ha,hk⟩ := Mixed.shift P rows
  obtain ⟨code,f,hp⟩ := (layout X k s hy h).plan T
  refine ⟨C.solve T (radius_small X k).le a,
    List.mem_map.mpr ⟨a,List.mem_range.mpr (mem_range.mp ha),rfl⟩,?_⟩
  apply le_trans _ (hp.score hd ha)
  have he : 1-8*e ≤ (1-11*η)*Position.mass*(1-e) := by norm_num [Position.mass,η,e,n]
  have hu : 0 ≤ (1-11*η)*Position.mass := by norm_num [Position.mass,η,e,n]
  apply add_le_add le_rfl
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (X.value_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk hu)

theorem mixed_score (hp : 0 < X.value s)
    (hm : ((classes X k s).mass hp).M - 6*b ≤ share X s (pushed X k s y).tasks)
    (hv : ∀ d, share X s (exceptional (classes X k s) (pushed X k s y) D d) ≤ 9*b) :
    Covers X s (mixedOutputs X k ids hn all)
      (Transport.mixedScore (q := (classes X k s).mass hp)) := by
  obtain ⟨a,ha,hh⟩ := mixed_solve X k ids hn all s h hy hd
  let P := classes X k s
  let rows := pushed X k s y
  let U := tiny P rows
  have hp' : (0:ℝ) < X.value s := Rat.cast_pos.mpr hp
  have he : (0:ℝ) ≤ f := by norm_num [f]
  have hb : (0:ℝ) ≤ b := by norm_num [b]
  have ht : X.value U ≤ X.value s :=
    X.value_mono ((filter_subset _ _).trans ((filter_subset _ _).trans (Position.sub_near P)))
  have hh' : (X.value P.H:ℝ) + X.value rows.tasks + (1-8*f)*(X.value U:ℝ) ≤ X.value a.tasks := by
    rw [← cast_e]; exact_mod_cast hh
  have hsum : share X s U + share X s (exceptional P rows D false) +
      share X s (exceptional P rows D true) = (P.mass hp).S := by
    rw [share,share,share,← add_div,← add_div,← mul_add,← mul_add,
      ← Rat.cast_add,← Rat.cast_add]
    change 3*((P.X.value (tiny P rows) + P.X.value (exceptional P rows D false) +
      P.X.value (exceptional P rows D true) : ℚ):ℝ) / _ = _
    rw [Mixed.value]
    rfl
  have hhm : (P.mass hp).M - 6*b ≤ share X s rows.tasks := hm
  have hb' : (P.mass hp).H + (P.mass hp).M + (P.mass hp).S - 25*b ≤
      share X s P.H + share X s rows.tasks + share X s U := by
    change (P.mass hp).H + (P.mass hp).M + (P.mass hp).S - 25*b ≤
      (P.mass hp).H + share X s rows.tasks + share X s U
    have hu (d) : share X s (exceptional P rows D d) ≤ 9*b := hv d
    linarith only [hsum,hhm,hu false,hu true,hb]
  refine ⟨a,ha,?_⟩
  change ((P.mass hp).H + (P.mass hp).M + (P.mass hp).S - 25*b - 2^16*f)*(X.value s:ℝ) ≤
    3*(X.value a.tasks:ℝ)
  apply (mul_le_mul_of_nonneg_right (sub_le_sub hb' le_rfl) hp'.le).trans
  rw [share,share,share,sub_mul,add_mul,add_mul,div_mul_cancel₀ _ hp'.ne',
    div_mul_cancel₀ _ hp'.ne',div_mul_cancel₀ _ hp'.ne']
  linarith only [hh',mul_nonneg he hp'.le,mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ) |>.mpr ht) he]

end SAP.Quantitative.Cutoff
