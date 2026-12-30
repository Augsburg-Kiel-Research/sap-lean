/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TinyCells

@[expose] public section

namespace SAP.Tiny.Grid
variable (G : Grid)

/-- The last disjunct ensures availability even on the narrower side of
a tall task. The first disjunct uses the actual old address. -/
structure Location (s : ℚ) (b : ℝ) (c : G.Cell) : Prop where
  scale : G.γ^2*s/32 ≤ pow2 c.1
  bound : pow2 c.1 ≤ s
  lower : G.source c ≤ b
  upper : b < (G.source c:ℝ) + G.step c.1
  access : (G.right c:ℝ) ≤ (1-2*(G.γ:ℝ))*b ∨ G.right c ≤ G.γ*s/2

variable {s : ℚ} {b : ℝ}

theorem reserve_index (hs : 0 < s) (hb : 0 ≤ b) (ht : b < ((G.γ^2*s/16:ℚ):ℝ)) :
    ∃ c, G.Location s b c ∧ c.2.val = G.n ∧ 2*b ≤ G.step c.1 := by
  let k := level (G.γ*s/4)
  have hg := G.pos
  have hl := G.small
  have h : pow2 k ≤ G.γ*s/4 ∧ G.γ*s/4 < 2*pow2 k := bracket (by positivity)
  let c : G.Cell := (k,⟨G.n,by omega⟩)
  have he : G.source c = 0 := by simp [source,c]
  have hw : G.γ^2*s/16 < G.step k := by
    unfold step
    linarith only [mul_lt_mul_of_pos_left h.2 hg,mul_pos (pow_pos hg 2) hs]
  have hh : 2*b ≤ G.step c.1 := by
    have he : 2*(G.γ^2*s/16) ≤ G.step k := by
      unfold step
      linarith only [mul_lt_mul_of_pos_left h.2 hg]
    have h' := Rat.cast_le (K := ℝ) |>.mpr he
    rw [Rat.cast_mul,Rat.cast_ofNat] at h'
    exact le_trans (by linarith only [ht] : 2*b ≤ 2*((G.γ^2*s/16:ℚ):ℝ)) h'
  refine ⟨c,⟨?_,?_,?_,?_,?_⟩,rfl,hh⟩
  · change _ ≤ pow2 k
    linarith only [h.2,mul_le_mul_of_nonneg_right hl (mul_pos hg hs).le,mul_pos hg hs]
  · change pow2 k ≤ _
    linarith only [h.1,mul_le_mul_of_nonneg_right hl hs.le,hs]
  · rwa [he,Rat.cast_zero]
  · rw [he,Rat.cast_zero,zero_add]
    exact ht.trans (Rat.cast_lt.mpr hw)
  · right
    apply (G.band c).2.trans
    change (1-3*G.γ)*pow2 (k+1) ≤ _
    rw [succ]
    linarith only [h.1,mul_pos hg (positive k)]

theorem reserve (hs : 0 < s) (hb : 0 ≤ b) (ht : b < ((G.γ^2*s/16:ℚ):ℝ)) :
    ∃ c, G.Location s b c := by
  obtain ⟨c,hc,_⟩ := G.reserve_index hs hb ht
  exact ⟨c,hc⟩

theorem normal_index (hs : 0 < s) (h : ((G.γ^2*s/16:ℚ):ℝ) ≤ b) (ht : b ≤ s) :
    ∃ c, G.Location s b c ∧ c.2.val ≠ G.n := by
  have hg := G.pos
  have hb : 0 < b := (Rat.cast_pos.mpr (by positivity : 0 < G.γ^2*s/16)).trans_le h
  obtain ⟨k,hl,hr⟩ := exists_mem_Ico_zpow hb (by norm_num : (1:ℝ) < 2)
  have hk : (pow2 k:ℝ) ≤ b := by simpa [pow2] using hl
  have hk' : b < (pow2 (k+1):ℝ) := by simpa [pow2] using hr
  rw [succ,Rat.cast_mul,Rat.cast_ofNat] at hk'
  let j := ⌊(b-pow2 k)/G.step k⌋₊
  have hw : 0 < (G.step k:ℝ) := Rat.cast_pos.mpr (G.step_pos k)
  have hw' : (G.n:ℝ) * G.step k = pow2 k := by exact_mod_cast G.full k
  have hl' : (j:ℝ)*G.step k ≤ b-pow2 k :=
    (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hk) hw.le))
  have hr' : b-pow2 k < ((j:ℝ)+1)*G.step k :=
    (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  have hj : j < G.n := by
    exact_mod_cast (lt_of_mul_lt_mul_right (by linarith : (j:ℝ)*G.step k < (G.n:ℝ)*G.step k) hw.le)
  let c : G.Cell := (k,⟨j,by omega⟩)
  have he : (G.source c:ℝ) = (pow2 k:ℝ) + (j:ℝ)*G.step k := by simp [source,c,hj.ne]
  have hle : (G.source c:ℝ) ≤ b := by rw [he]; linarith
  refine ⟨c,⟨?_,Rat.cast_le.mp (hk.trans ht),hle,?_,.inl ?_⟩,hj.ne⟩
  · apply (Rat.cast_le (K := ℝ)).mp
    change _ ≤ (pow2 k:ℝ)
    push_cast at h ⊢
    linarith
  · rw [he]
    change b < _ + (G.step k:ℝ)
    linarith
  · have hh := Rat.cast_le (K := ℝ) |>.mpr (G.ordinary c hj.ne)
    push_cast at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hle (by
      have hh' : (G.γ:ℝ) ≤ 1/32 := by simpa using Rat.cast_le (K := ℝ) |>.mpr G.small
      linarith))

theorem normal (hs : 0 < s) (h : ((G.γ^2*s/16:ℚ):ℝ) ≤ b) (ht : b ≤ s) :
    ∃ c, G.Location s b c := by
  obtain ⟨c,hc,_⟩ := G.normal_index hs h ht
  exact ⟨c,hc⟩

theorem locate (hs : 0 < s) (hb : 0 ≤ b) (ht : b ≤ s) :
    ∃ c, G.Location s b c := by
  rcases lt_or_ge b ((G.γ^2*s/16:ℚ):ℝ) with h|h
  · exact G.reserve hs hb h
  · exact G.normal hs h ht

end SAP.Tiny.Grid
