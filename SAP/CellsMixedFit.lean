/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedPlan

@[expose] public section

/-!
# Feasibility after rounding both medium rows

The two original edge clearances sum to at most the pair slack.
Each new clearance uses the contracted old one plus at most one
share of its own minimum slack. These two shares fit simultaneously.
-/
namespace SAP.Mixed.Plan
open Finset Tiny Cells
open Quantitative.Cutoff (e)
open Quantitative.Path.Sweep (Here)
open Menu (tall Item amount cut gap address controls)

variable {ι : Type} [Fintype ι] [LinearOrder ι] {m : ℕ}
    {P : Classes ι} {T : Schedule P.X m} {rows : Answer ι} {y : ι → ℝ}
    {code : ι → Item P.X P.r m} {f : Fin m → Controls.Frame (Item P.X P.r m)}
    (h : Plan P T rows y code f) {i j : ι} {t : Fin m} {d b : Bool}

include h

theorem pair (hi : owns P rows false i) (hj : owns P rows true j)
    (hne : i ≠ j) (hm : P.X.Meet i j) :
    gap false (code i) + P.X.height i + P.X.height j + gap true (code j) ≤ P.X.capacity := by
  obtain ⟨hl,hd⟩ := hi.resolve_left (fun hl =>
    hne (h.layout.unique true _ _ (Or.inl hl) hj hm))
  obtain ⟨hu,hb⟩ := h.layout.partner hl hj hm
  have ho := h.layout.order i hl j hu hd hb hm
  have hh : old P y false i + old P y true j ≤
      (P.X.capacity:ℝ) - (P.X.height i + P.X.height j) := by
    apply (add_le_add (min_le_right _ _) (min_le_right _ _)).trans
    change y i + ((P.X.capacity:ℝ)-y j-P.X.height j) ≤ _
    linarith only [ho]
  have h₀ : (0:ℝ) ≤ e := Rat.cast_nonneg.mpr trial.pos.le
  have h₁ : (0:ℝ) ≤ 1-2*e := by norm_num [e,Quantitative.Cutoff.n]
  have hl' := (h.info _ _ hi).upper hl
  have hu' := (h.info _ _ hj).upper hu
  rw [hd,(h.info _ _ hi).value] at hl'
  rw [hb,(h.info _ _ hj).value] at hu'
  have hv := Rat.cast_le (K := ℝ) |>.mpr (h.layout.pair_limit hl hu hne hm)
  have hw := Rat.cast_le (K := ℝ) |>.mpr (h.layout.pair_limit hu hl hne.symm (P.X.meet_symm hm))
  rw [Rat.cast_sub,Rat.cast_add] at hv hw
  have hk : ¬ tall P.X P.r (code j).1 := by rw [h.owner]; exact h.layout.not_tall hu
  rw [gap,gap,ite_eq_right (by simp),ite_eq_right (by simp [hk])]
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_add]
  linarith only [hl',hu',mul_le_mul_of_nonneg_left hh h₁,mul_le_mul_of_nonneg_left hv h₀,
    mul_le_mul_of_nonneg_left hw h₀]

omit [LinearOrder ι] in
theorem same (hi : owns P rows d i) (hj : owns P rows b i) :
    address d (code i) = address b (code i) := by
  by_cases ht : i ∈ P.H
  · have hm := (h.layout.tall_iff hi).mpr ht
    simp [address,h.owner,hm]
  · rw [← (hi.resolve_left ht).2,← (hj.resolve_left ht).2]

omit [LinearOrder ι] in
theorem fits (hi : owns P rows d i) (ha : Here T i t.val) :
    let C := controls T P.r h.layout.radius
    C.free (f t) false + P.X.height i + C.free (f t) true ≤ P.X.capacity := by
  dsimp only
  rcases hi with ht|⟨hm,he⟩
  · rw [h.width_at (t := t) (show owns P rows false i from Or.inl ht) ha,
      h.width_at (t := t) (show owns P rows true i from Or.inl ht) ha,h.both ht]
  · have hu := h.upper t false
    have hv := h.upper t true
    linarith only [h.layout.short _ hm,hu,hv]

theorem two (hi : owns P rows d i) (hj : owns P rows b j) (hm : P.X.Meet i j) :
    if i = j then address d (code i) = address b (code j)
    else address d (code i) + P.X.height i ≤ address b (code j) ∨
      address b (code j) + P.X.height j ≤ address d (code i) := by
  split
  next he => subst j; exact h.same hi hj
  next he =>
    have hd : d ≠ b := by rintro rfl; exact he (h.layout.unique _ _ _ hi hj hm)
    cases d <;> cases b
    · contradiction
    · left
      change gap false (code i) + _ ≤ _
      linarith only [h.high_end hj,h.pair hi hj he hm]
    · right
      change gap false (code j) + _ ≤ _
      linarith only [h.high_end hi,h.pair hj hi (Ne.symm he) (P.X.meet_symm hm)]
    · contradiction

theorem valid (t : Fin m) : (controls T P.r h.layout.radius).Good T (t,f t) := by
  intro d v hv
  obtain ⟨i,hi,ha,rfl⟩ := (h.drawn t d v).mp hv
  let C := controls T P.r h.layout.radius
  have hc := h.info d i hi
  have hw : C.space d (code i) = gap d (code i) := min_eq_left (hc.offered _ hi).2
  simp only [show (controls T P.r h.layout.radius).label (code i) = i from h.owner i]
  refine ⟨ha,hc.witness.1,h.witness (t := t) hi ha,h.layout.height hi,
    (h.layout.bounds hi).1.trans_eq hc.value.symm,(hc.offered _ hi).1.trans_eq hw.symm,?_,?_,?_⟩
  · change C.free (f t) false ≤ address d (code i)
    cases d
    · exact (h.width_at (t := t) hi ha).le
    · have h₁ : C.free (f t) true = gap true (code i) := h.width_at (t := t) hi ha
      have hh : C.free (f t) false + P.X.height i + C.free (f t) true ≤ P.X.capacity :=
        h.fits (t := t) hi ha
      linarith only [h.high_end hi,h₁,hh]
  · change address d (code i) + P.X.height i ≤ P.X.capacity - C.free (f t) true
    cases d
    · have h₁ : C.free (f t) false = address false (code i) := h.width_at (t := t) hi ha
      have hh : C.free (f t) false + P.X.height i + C.free (f t) true ≤ P.X.capacity :=
        h.fits (t := t) hi ha
      linarith only [h₁,hh]
    · rw [h.high_end hi]
      exact (sub_le_sub_left (h.width_at (t := t) hi ha).le _)
  · intro b l hl
    obtain ⟨j,hj,hj',rfl⟩ := (h.drawn t b l).mp hl
    rw [show (controls T P.r h.layout.radius).label (code j) = j from h.owner j]
    exact h.two hi hj (ha.meet hj')

end SAP.Mixed.Plan
