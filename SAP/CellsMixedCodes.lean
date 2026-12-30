/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedLayout

@[expose] public section

/-!
# The comparison's controller records

When a medium minimum is below the outer band, its minimizing slot
contains a pair. The two tasks also meet at an input arrival. Use this
arrival as the witness, since the opposite minimum there is no larger.
-/
namespace SAP.Mixed
open Finset Tiny Cells
open Quantitative.Cutoff (e)
open Quantitative.Path.Sweep (Here)
open Quantitative.Rows (width width_attained width_slack live slack)
open Menu (tall Item amount cut gap address controls)

variable {ι : Type} {P : Classes ι} (T : Schedule P.X m) (rows : Answer ι)

def Witness (i : ι) (t : Fin m) :=
  Here T i t.val ∧ (measure P rows i = P.r ∨
    ∀ d, ∃ j, owns P rows d j ∧ Here T j t.val ∧ measure P rows j ≤ measure P rows i)

variable {T rows} {y : ι → ℝ} (h : Layout P rows y) {d : Bool} {i j : ι}

include h in
theorem Layout.med (hi : i ∈ rows.tasks) : measure P rows i = minimum P rows i := by
  rw [measure,ite_eq_right (h.not_tall hi)]

theorem tall_measured (hi : i ∈ P.H) : measure P rows i = P.residual i := by
  rw [measure,ite_eq_left (show tall P.X P.r i from (mem_filter.mp hi).2)]

include h in
theorem Layout.pair_limit [LinearOrder ι] (hi : i ∈ rows.tasks) (hj : j ∈ rows.tasks)
    (hne : i ≠ j) (hm : P.X.Meet i j) :
    measure P rows i ≤ P.X.capacity - (P.X.height i + P.X.height j) := by
  obtain ⟨t,ha,hb⟩ := P.X.meet_iff.mp hm
  rw [h.med hi,minimum,← h.rows_ok.pair_slack hi hj hne ha hb]
  exact (min_le_right _ _).trans (width_slack P.X rows i t ha)

include h in
theorem Layout.witness [LinearOrder ι] (T : Schedule P.X m) (hi : owns P rows d i) :
    ∃ t, Witness (P := P) T rows i t := by
  let t₀ : Fin m := ⟨T.first i,(T.length i).trans_lt (T.ends _)⟩
  have ha : Here T i t₀.val := ⟨le_rfl,T.length _⟩
  rcases hi with hi|⟨hi,hd⟩
  · exact ⟨t₀,ha,Or.inr fun _ => ⟨i,Or.inl hi,ha,le_rfl⟩⟩
  by_cases he : measure P rows i = P.r
  · exact ⟨t₀,ha,Or.inl he⟩
  have hm : width P.X rows i < P.r := lt_of_not_ge (fun hh =>
    he ((h.med hi).trans (min_eq_left hh)))
  have heq : measure P rows i = width P.X rows i :=
    (h.med hi).trans (min_eq_right hm.le)
  obtain ⟨u,hu,hw⟩ := width_attained P.X rows i
  have hn : ∃ j ∈ live P.X rows u, i ≠ j := by
    by_contra hn
    have hh : live P.X rows u = {i} := eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨hi,hu⟩,fun l hl => (of_not_not fun h => hn ⟨l,hl,h⟩).symm⟩
    rw [slack,hh,sum_singleton] at hw
    linarith only [hm,hw,h.short _ hi,h.radius]
  obtain ⟨j,hj,hne⟩ := hn
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have meet := P.X.meet_of_active hu hj'
  obtain ⟨t,ht,ht'⟩ := Levels.simultaneous T meet
  have opposite : side rows i ≠ side rows j := by
    intro he
    exact hne (h.unique _ i j (Or.inr ⟨hi,he⟩) (Or.inr ⟨hj,rfl⟩) meet)
  refine ⟨t,ht,Or.inr fun b => ?_⟩
  by_cases hb : side rows i = b
  · exact ⟨i,Or.inr ⟨hi,hb⟩,ht,le_rfl⟩
  have hb' : side rows j = b := by
    cases b <;> cases hj : side rows j <;> cases hi : side rows i <;> simp_all
  refine ⟨j,Or.inr ⟨hj,hb'⟩,ht',?_⟩
  rw [heq,← hw,h.med hj]
  exact (min_le_right _ _).trans (width_slack _ _ _ _ hj')

variable [Fintype ι]

structure Record (P : Classes ι) (T : Schedule P.X m) (rows : Answer ι) (y : ι → ℝ)
    (i : ι) (v : Item P.X P.r m) : Prop where
  id : v.1 = i
  value : amount v = measure P rows i
  witness : Witness (P := P) T rows i v.2.2.1
  offered : ∀ d, owns P rows d i → e*amount v/2 ≤ gap d v ∧ gap d v ≤ amount v
  old : ∀ d, owns P rows d i → (1-2*(e:ℝ))*Mixed.old P y d i ≤ gap d v
  upper : ∀ _ : i ∈ rows.tasks,
    (cut v:ℝ) ≤ (1-2*(e:ℝ))*Mixed.old P y (side rows i) i + e*amount v

include h in
theorem Layout.record [LinearOrder ι] (T : Schedule P.X m) (hi : owns P rows d i) :
    ∃ v, Record P T rows y i v := by
  obtain ⟨t,ht⟩ := h.witness T hi
  let v (k : Choice) : Item P.X P.r m := (i,⟨measure P rows i,h.measured⟩,t,k)
  have he (k : Choice) : amount (v k) = measure P rows i := min_eq_right (h.bounds hi).2
  have hc (k : Choice) : cut (v k) = trial.split (measure P rows i) k := by
    rw [cut,he]
  by_cases hh : i ∈ P.H
  · have hb := (Classes.mem_tall hh).1
    have hu : y i ≤ (P.residual i:ℝ) := by
      rw [Classes.residual,Rat.cast_sub]; linarith only [h.fits.top _ hb]
    have hn : 0 ≤ e*P.residual i/2 :=
      div_nonneg (mul_nonneg trial.pos.le (sub_nonneg.mpr (h.fits.height _ hb))) (by norm_num)
    obtain ⟨k,⟨hl,hr⟩,h₁,h₂⟩ := trial.rounded (h.fits.bottom _ hb) hu
    have hm : tall P.X P.r i := (mem_filter.mp hh).2
    have ha : (v k).1 = i := rfl
    have hp : (0:ℝ) ≤ 1-2*e := by norm_num [e,Quantitative.Cutoff.n]
    refine ⟨v k,rfl,he k,ht,?_,?_,fun hi => False.elim (h.not_tall hi hm)⟩
    · intro b _
      rw [gap,ha,hc,he,tall_measured hh]
      change e*P.residual i/2 ≤ trial.split (P.residual i) k at hl
      change e*P.residual i/2 ≤ P.residual i - trial.split (P.residual i) k at hr
      split <;> constructor <;> linarith only [hl,hr,hn]
    · intro b _
      rw [gap,ha,hc,he,tall_measured hh]
      apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hp)
      cases b
      · exact h₁
      · rw [ite_eq_left ⟨rfl,hm⟩,Rat.cast_sub]
        change (1-2*(e:ℝ))*((P.X.capacity:ℝ)-y i-P.X.height i) ≤ _
        rw [show (P.X.capacity:ℝ)-y i-P.X.height i = (P.residual i:ℝ)-y i by
          rw [Classes.residual,Rat.cast_sub]; ring]
        exact h₂
  · obtain ⟨hm,rfl⟩ := hi.resolve_left hh
    obtain ⟨hb,hu⟩ := h.old_bounds hi
    obtain ⟨k,hl,hr,h₁,h₂⟩ := Menu.round_medium hb hu
    have htall : ¬ tall P.X P.r (v k).1 := h.not_tall hm
    have hg (b) : gap b (v k) = trial.split (measure P rows i) k := by simp [gap,htall,hc]
    refine ⟨v k,rfl,he k,ht,?_,?_,?_⟩
    · intro b _
      rw [hg,he]
      exact ⟨hl,hr⟩
    · intro b h'
      rw [hg,← (h'.resolve_left hh).2]
      exact h₁
    · intro _
      rw [hc,he]
      exact h₂

end SAP.Mixed
