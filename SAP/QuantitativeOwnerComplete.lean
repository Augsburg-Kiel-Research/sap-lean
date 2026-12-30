/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerExecute

@[expose] public section

/-!
# The recovery algorithm

For every cutoff, enumerate two displacement parameters, two sides and
all shifts. Each comparison coloring and marking is represented by the
sweep. None of these random outcomes are inputs to the algorithm.
-/
namespace SAP.Quantitative.Cutoff

open Finset Owner
open scoped Classical
noncomputable section

variable {ι : Type} [LinearOrder ι] [Fintype ι] (X : Instance ι) (k : ℕ)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)

def ownerOutputs : List (Answer ι) :=
  ([49/100,8/100] : List ℚ).flatMap fun d =>
    [false,true].flatMap fun z =>
      (List.range n).map fun a => (Trial.job X k ids hn all d z a).run

theorem ownerOutputs_valid (b : Answer ι) (hb : b ∈ ownerOutputs X k ids hn all) :
    X.Valid b := by
  obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hb
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hd
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
  exact (Trial.job X k ids hn all d z a).valid

theorem owner_member {d : ℚ} (hd : d = 49/100 ∨ d = 8/100) (z : Bool)
    {a : ℕ} (ha : a ∈ range n) :
    (Trial.job X k ids hn all d z a).run ∈ ownerOutputs X k ids hn all := by
  exact List.mem_flatMap.mpr ⟨d,by simpa using hd,List.mem_flatMap.mpr
    ⟨z,by cases z <;> simp,List.mem_map.mpr ⟨a,List.mem_range.mpr (mem_range.mp ha),rfl⟩⟩⟩

theorem owner_complete (s : Finset ι) (hs : Retained X k s) (hp : 0 < X.value s)
    (y : ι → ℝ) (D : ι → Bool) (z : Bool) (hy : X.Fits s y)
    (hd : Position.Sides (classes X k s) y D)
    (hh : 1/2^32 < ((classes X k s).mass hp).H)
    (hr : (⟨classes X k s,y,D,z,hy,hd,radius_small X k⟩ : Owner.Data ι).Ready hp) :
    ∃ score, Covers X s (ownerOutputs X k ids hn all) score ∧ 2+Quantitative.b < score := by
  let Q : Owner.Data ι := ⟨classes X k s,y,D,z,hy,hd,radius_small X k⟩
  let L : Line Q.X := Line.ofSchedule (Cells.Fixed.schedule X ids hn all)
  by_contra hn'
  have bound {c : Paint} {U : Layout Q c} (T : Trial U) (d : ℚ)
      (hd : d = 49/100 ∨ d = 8/100)
      (hl : U.scene.Listed (Owner.menu X (radius X k) d)) : T.result hp ≤ 2+Quantitative.b := by
    obtain ⟨a,ha,he⟩ := T.execute k ids hn all d hl rfl hs hp rfl rfl rfl
    refine le_of_not_gt fun h => hn' ⟨T.result hp,?_,h⟩
    refine ⟨_,owner_member X k ids hn all hd z ha,?_⟩
    have hv : 0 ≤ (2:ℝ)^16*f := by norm_num [f]
    rw [sub_mul]
    exact (sub_le_self _ (mul_nonneg hv (Rat.cast_nonneg.mpr hp.le))).trans
      ((T.normalized hp).trans (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr he) (by norm_num)))
  apply Q.finish L hp hr hh
  · intro c
    have h := bound (obvious Q c L) (49/100) (.inl rfl) (basic_listed Q c _)
    exact (obvious_result (Q := Q) (c := c) L hp).symm.trans_le h
  intro c E
  have h := bound E.trial (8/100) (.inr rfl) (E.listed _)
  exact (E.result hp).symm.trans_le h

end
end SAP.Quantitative.Cutoff
