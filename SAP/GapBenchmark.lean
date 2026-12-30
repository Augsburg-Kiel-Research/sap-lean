/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Gap

@[expose] public section

/-! A slit comparison inside any prescribed gap. The admissible set U is
determined by the gap. It can contain tasks outside the comparison s. -/
namespace SAP.Gap
open Finset Slit Cells
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {s : Finset ι}
    {y : ι → ℝ} {d v r w η : ℚ} {m q n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem margin (p : Trial X.capacity η d v r w m q n) : 2*r < X.capacity := by
  linarith only [p.fill,mul_pos (Nat.cast_pos (α := ℚ) |>.mpr p.cells) p.width]

theorem benchmark (p : Trial X.capacity η d v r w m q n) (ids : List ι)
    (all : ∀ i, i ∈ ids) {U : Finset ι} (hs : s ⊆ U) (hy : X.Fits s y)
    (hh : ∀ i ∈ s, X.height i ≤ X.capacity - 4*n*w)
    (ht : ∀ i ∈ tiny X d s, X.height i ≤ w ∧ X.height i ≤ delta η*v) :
    let Y := crop X U (margin p)
    ∃ (a : Answer ι) (x : ι → Fin m → ℚ), Y.Valid a ∧
      (∀ j ∈ a.tasks, d ≤ Y.height j ∧ a.addr j ∈ menu Y 0 v d m q ids) ∧
      Fractional Y (fun _ => v) η x ∧
      (∀ i c, 0 < x i c → Free Y (edge 0 v) (fun _ => v) a i c) ∧
      (1-η)*(X.value (med X d s)/2 + (1-1/n)*X.value (tiny X d s)) ≤
        Y.value a.tasks + fractionalValue Y x := by
  let Y := crop X U (margin p)
  obtain ⟨t,z,sub,hz,top,gain⟩ := good_slit hy (Rat.cast_pos.mpr p.slit) p.choices
    (by exact_mod_cast p.bands) (by intro i hi; exact_mod_cast hh i hi)
  have hc : Central X t (shift X z d v r) r v d := by
    obtain ⟨ha,hb,hc⟩ := clearance hz top (Rat.cast_pos.mpr p.medium)
      (Rat.cast_nonneg.mpr p.width.le) (Rat.cast_nonneg.mpr p.margin)
      (q := q) (by exact_mod_cast p.count) (by exact_mod_cast p.slack)
    exact ⟨ha,hb,hc⟩
  have sm : tiny Y d t ⊆ tiny X d s := filter_subset_filter _ sub
  have hq : Y.capacity ≤ q*d := (sub_le_self _ (by linarith [p.margin] : 0 ≤ 2*r)).trans p.count
  have hfill : 2*0 + (m:ℚ)*v = Y.capacity := by
    change _ = X.capacity - 2*r
    linarith only [p.fill]
  obtain ⟨a,x,ha,hm,hg,hf,free,val⟩ := (translate X U (margin p) hc).comparison ids all
    p.medium hq le_rfl p.width p.cells hfill p.positive p.small (fun i hi => (ht _ (sm hi)).2)
  refine ⟨a,x,ha,fun j hj => ⟨(mem_filter.mp (hm ▸ hj : j ∈ med Y d t)).2,hg j hj⟩,
    hf,free,?_⟩
  have total := (shares (n := n) p.narrow (fun i hi => (ht i hi).1)).trans gain
  rw [hm,val,same X U (margin p) (s := med Y d t) ((filter_subset _ _).trans (sub.trans hs)),
    same X U (margin p) (s := tiny Y d t) ((filter_subset _ _).trans (sub.trans hs))]
  have e := mul_le_mul_of_nonneg_left total (show 0 ≤ 1-η by linarith [p.small])
  rw [← value_split X d t] at e
  change _ ≤ X.value (med X d t) + (1-η)*X.value (tiny X d t)
  linarith only [e,mul_nonneg p.positive.le (X.value_nonneg (med X d t))]

end SAP.Gap
