/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsJointSize
public import SAP.GapBenchmark

@[expose] public section

/-! Gap subroutine. Input labels U may be any subset of the input.
All outputs use only those labels and keep the two outer bands clear. -/
namespace SAP.Gap
open Finset Slit Cells
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {s : Finset ι}
    {y : ι → ℝ} {d v r w η : ℚ} {m q n : ℕ}
    (p : Trial X.capacity η d v r w m q n) (ids : List ι)
    (hn : ids.Nodup) (all : ∀ i, i ∈ ids) (U : Finset ι)

def board : Board (crop X U (margin p)) (Fintype.card ι) m where
  T := Board.clock _ ids hn all
  grid := menu (crop X U (margin p)) 0 v d m q ids
  permit i _ := decide (d ≤ X.height i)
  lo := edge 0 v
  width _ := v

theorem bounds : (board p ids hn all U).Bounds := by
  let Y := crop X U (margin p)
  have he : 2*0 + (m:ℚ)*v = Y.capacity := by
    change _ = X.capacity - 2*r
    linarith only [p.fill]
  obtain ⟨hl,hu,hs⟩ := edges (X := Y) le_rfl p.width he
  exact ⟨fun _ => p.width,hl,hu,hs⟩

def outputs : List (Answer ι) :=
  ((board p ids hn all U).outputs (bounds p ids hn all U) η p.positive p.small).map (restore U r)

theorem count : (outputs p ids hn all U).length ≤ Fintype.card ι + 1 := by
  rw [outputs,List.length_map]
  apply Board.outputs_bound

theorem valid (b : Answer ι) (hb : b ∈ outputs p ids hn all U) : Inside X U r b := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  exact inside X U (margin p) p.margin ((board p ids hn all U).outputs_valid _ _ _ _ c hc)

theorem score (hs : s ⊆ U) (hy : X.Fits s y)
    (hh : ∀ i ∈ s, X.height i ≤ X.capacity - 4*n*w)
    (ht : ∀ i ∈ tiny X d s, X.height i ≤ w ∧ X.height i ≤ delta η*v) :
    ∃ b ∈ outputs p ids hn all U,
      (1-12*η)*(X.value (med X d s)/2 + (1-1/n)*X.value (tiny X d s)) ≤ X.value b.tasks := by
  obtain ⟨a,x,ha,hgrid,hx,hfree,hval⟩ := benchmark p ids all hs hy hh ht
  let Y := crop X U (margin p)
  let B := board p ids hn all U
  have allowed : Explicit.Allowed Y B.grid B.permit B.T.ids a :=
    ⟨ha,fun i hi => ⟨B.T.all i,(hgrid i hi).2,decide_eq_true (hgrid i hi).1⟩⟩
  obtain ⟨b,hb,hv⟩ := B.solve (bounds p ids hn all U) η p.positive p.small a x allowed hx hfree
  refine ⟨restore U r b,List.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
  rw [value X U (margin p)]
  let V := X.value (med X d s)/2 + (1-1/n)*X.value (tiny X d s)
  have hn' : 1 ≤ (n:ℚ) := by exact_mod_cast p.choices
  have hv' : 0 ≤ V := by
    have hu : 0 ≤ 1-1/(n:ℚ) := sub_nonneg.mpr (one_div_le_one_div_of_le
      (by norm_num : (0:ℚ) < 1) hn' |>.trans (by norm_num))
    exact add_nonneg (div_nonneg (X.value_nonneg _) (by norm_num))
      (mul_nonneg hu (X.value_nonneg _))
  have hm := mul_le_mul_of_nonneg_left hval (show 0 ≤ 1-11*η by linarith [p.small])
  change (1-11*η)*((1-η)*V) ≤ (1-11*η)*(Y.value a.tasks + fractionalValue Y x) at hm
  change (1-12*η)*V ≤ Y.value b.tasks
  change Y.value a.tasks + (1-11*η)*fractionalValue Y x ≤ Y.value b.tasks at hv
  linarith only [hv,hm,mul_nonneg (sq_nonneg η) hv',mul_nonneg p.positive.le (Y.value_nonneg a.tasks)]

end SAP.Gap
