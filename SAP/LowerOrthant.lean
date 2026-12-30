/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerShape

@[expose] public section

/-! # The product upper bound by convexity along coordinate axes -/

namespace SAP.Lower.Shape
open Function Set Filter Topology
noncomputable section

variable {J : Quad → ℝ} {g : Quad → Quad} {H : Quad → Fin 4 → Fin 4 → ℝ}
    (A : Shape J g H)
include A

theorem axis_inside (x : Quad) (hx : inside x) (i : Fin 4) :
    J x ≤ x i * J (update x i 1) := by
  let y := update x i 0
  let v := fun j => if j = i then (1:ℝ) else 0
  have he : ∀ s, along y v s = update x i s := by
    intro s
    ext j
    by_cases h : j = i <;> simp [along,y,v,h]
  have hv : ∀ j, 0 ≤ v j := fun j => by unfold v;split <;> norm_num
  have hc : ∀ s ∈ Icc (0:ℝ) 1, InBox 0 (along y v s) := by
    intro s hs j
    rw [he]
    by_cases h : j = i
    · simpa [h] using hs
    · simp [h,(hx j).1.le,(hx j).2.le]
  have hi : ∀ s ∈ Ioo (0:ℝ) 1, inside (along y v s) := by
    intro s hs j
    rw [he]
    by_cases h : j = i
    · simpa [h] using hs
    · simp [h,hx j]
  have h0 := A.support y v hv hc hi (a := x i) (hx i) 0 (by simp)
  have h1 := A.support y v hv hc hi (a := x i) (hx i) 1 (by simp)
  have hb := A.bottom _ (hc 0 (by simp)) i (by simp [he])
  rw [hb,he,update_eq_self] at h0
  rw [he,update_eq_self,he] at h1
  linarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (hx i).2.le),
    mul_le_mul_of_nonneg_left h1 (hx i).1.le]

omit A in
theorem update_one {x : Quad} (hx : InBox 0 x) (i : Fin 4) : InBox 0 (update x i 1) := by
  intro j
  by_cases h : j = i
  · simp [h]
  · simpa [h] using hx j

theorem axis (x : Quad) (hx : InBox 0 x) (i : Fin 4) :
    J x ≤ x i * J (update x i 1) := by
  let z := fun ε j => clip ε (x j)
  have he : z 0 = x := by ext j; simp [z,clip]
  have hc : Continuous z := by
    apply continuous_pi
    intro j
    exact continuous_id.add
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const)
  have hi : ∀ᶠ ε in 𝓝[>] (0:ℝ), inside (z ε) := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)] with ε hu hl
    have hp : 0 < ε := hl
    intro j
    have hb := clip_bounds hp hu (hx j).1 (by simpa using (hx j).2)
    exact ⟨hp.trans_le hb.1,hb.2.1.trans_lt (by linarith)⟩
  have hb : ∀ᶠ ε in 𝓝[>] (0:ℝ), InBox 0 (z ε) := by
    filter_upwards [hi] with ε h
    intro j;simpa using And.intro (h j).1.le (h j).2.le
  have ht : Tendsto z (𝓝[>] (0:ℝ)) (𝓝 x) := by
    simpa only [he] using hc.continuousAt.continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have ht' : Tendsto (fun ε => update (z ε) i 1) (𝓝[>] (0:ℝ)) (𝓝 (update x i 1)) := by
    simpa only [he] using ((hc.update i continuous_const).continuousAt.continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  have h1 := (A.continuous x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hb⟩)
  have h2 := (A.continuous _ (update_one hx i)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht',hb.mono fun _ h => update_one h i⟩)
  exact le_of_tendsto_of_tendsto h1 (((continuous_apply i).tendsto x |>.comp ht).mul h2)
    (hi.mono fun ε h => A.axis_inside (z ε) h i)

theorem product_bound (x : Quad) (hx : InBox 0 x) : J x ≤ ∏ i, x i := by
  suffices hh : ∀ S : Finset (Fin 4), ∀ z : Quad, InBox 0 z →
      (∀ j, j ∉ S → z j = 1) → J z ≤ ∏ j ∈ S, z j by
    exact hh Finset.univ x hx (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z _ hz
    have he : z = fun _ => 1 := funext fun j => hz j (by simp)
    simp [he,A.top]
  | @insert i S hi ih =>
    intro z h hz
    have he := ih (update z i 1) (update_one h i) (fun j hj => by
      by_cases hj' : j = i
      · simp [hj']
      · simp [hj',hz j (by simp [hj,hj'])])
    have hh : (∏ j ∈ S, update z i 1 j) = ∏ j ∈ S, z j :=
      Finset.prod_congr rfl fun j hj => update_of_ne (by rintro rfl; contradiction) _ _
    rw [hh] at he
    rw [Finset.prod_insert hi]
    exact (A.axis z h i).trans (mul_le_mul_of_nonneg_left he (h i).1)

end
end SAP.Lower.Shape
