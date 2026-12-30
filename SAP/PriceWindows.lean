/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PricePlan

@[expose] public section

/-! Windows use every L-th starting index. An endpoint fixed before a
shift belongs to exactly N windows, or N+1 expanded windows. -/
namespace SAP.Quantitative.Price.Plan
open Finset
variable (V : Plan) (k : ℤ)
def phase := (k%(V.L:ℤ)).toNat
def slice (n : ℕ) := (range n).image (fun t : ℕ => V.phase (k-t))

theorem lp : 0 < (V.L:ℤ) := by have := V.period; omega
theorem phase_eq : (V.phase k:ℤ) = k%(V.L:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ V.lp.ne')
theorem phase_lt : V.phase k < V.L := by
  have := V.phase_eq k
  have := Int.emod_lt_of_pos k V.lp
  omega

theorem sub (n : ℕ) : V.slice k n ⊆ range V.L := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  exact mem_range.mpr (V.phase_lt _)

theorem count {n : ℕ} (h : n ≤ V.L) : (V.slice k n).card = n := by
  unfold slice
  rw [card_image_iff.mpr,card_range]
  intro a ha b hb he
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have eq : k - a ≡ k - b [ZMOD (V.L:ℤ)] := by
    change V.phase (k-a) = V.phase (k-b) at he
    rw [Int.ModEq,← V.phase_eq,← V.phase_eq,he]
  have e := eq.sub_left k
  rw [sub_sub_cancel,sub_sub_cancel,Int.ModEq,
    Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at e
  omega

noncomputable section
theorem real_more : 1 < (V.v:ℝ) := by exact_mod_cast V.more

def rank (x : ℝ) : ℤ :=
  if h : 0 < x then (exists_mem_Ico_zpow h V.real_more).choose else 0

theorem bracket {x : ℝ} (h : 0 < x) :
    (V.scale (V.rank x):ℝ) ≤ x ∧ x < V.scale (V.rank x+1) := by
  rw [rank,dite_eq_left h]
  simpa only [scale,Rat.cast_zpow,Set.mem_Ico] using (exists_mem_Ico_zpow h V.real_more).choose_spec

theorem strict : StrictMono V.scale := zpow_right_strictMono₀ V.more
theorem positive : 0 < V.scale k := zpow_pos V.vp _
theorem add (l : ℤ) : V.scale (k+l) = V.scale k * V.scale l := zpow_add₀ V.vp.ne' _ _
theorem head_eq : V.scale (k+V.N) = V.q * V.scale k := by
  rw [add,mul_comm,show V.scale (V.N:ℤ) = V.q by rw [scale,zpow_natCast,q]]
theorem prev_eq : V.scale (k-1) = V.scale k / V.v := by
  rw [scale,zpow_sub₀ V.vp.ne',zpow_one,scale]

def hits (x : ℝ) := V.slice (V.rank x) V.N
def expanded (x : ℝ) := V.slice (V.rank x+1) (V.N+1)
variable {V k} {x : ℝ} {a : ℕ}

theorem mem_hits (h : 0 < x) (ha : a ∈ V.hits x) :
    ∃ k, V.phase k = a ∧ (V.scale k:ℝ) ≤ x ∧ x < V.q * (V.scale k:ℝ) := by
  obtain ⟨t,ht,ht'⟩ := mem_image.mp ha
  have := mem_range.mp ht
  obtain ⟨l,r⟩ := V.bracket h
  refine ⟨V.rank x-t,ht',(Rat.cast_le.mpr (V.strict.monotone (by omega))).trans l,?_⟩
  rw [← Rat.cast_mul,← head_eq]
  exact r.trans_le (Rat.cast_le.mpr (V.strict.monotone (by omega)))

theorem mem_expanded (lo : (V.scale k:ℝ)/V.v ≤ x) (hi : x < V.q*(V.scale k:ℝ)) :
    V.phase k ∈ V.expanded x := by
  rw [← Rat.cast_div,← prev_eq] at lo
  rw [← Rat.cast_mul,← head_eq] at hi
  obtain ⟨hl,hr⟩ := V.bracket ((Rat.cast_pos.mpr (V.positive _)).trans_le lo)
  have pl := V.strict.lt_iff_lt.mp (Rat.cast_lt.mp (lo.trans_lt hr))
  have pr := V.strict.lt_iff_lt.mp (Rat.cast_lt.mp (hl.trans_lt hi))
  refine mem_image.mpr ⟨(V.rank x+1-k).toNat,mem_range.mpr (by omega),?_⟩
  exact congrArg V.phase (by omega)

end
end SAP.Quantitative.Price.Plan
