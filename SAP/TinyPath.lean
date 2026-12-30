/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TinyLoad

@[expose] public section

/-! Round every tall rectangle once. This choice serves both sides at
every slot without knowing which group will use a particular cell. -/
namespace SAP.Tiny
open Finset Quantitative.Cutoff

abbrev Choice := Fin (2*trial.n+1)
variable {ι : Type} (P : Classes ι) (z : ι → Choice)

def roomOn (a : Bool) (j : ι) :=
  if a then P.residual j - trial.split (P.residual j) (z j)
  else trial.split (P.residual j) (z j)

noncomputable def clearance (X : Instance ι) (y : ι → ℝ) (a : Bool) (j : ι) : ℝ :=
  if a then (X.capacity:ℝ)-y j-X.height j else y j

structure Divided (y : ι → ℝ) : Prop where
  allowed : ∀ j ∈ P.H, trial.offered (P.residual j) (z j)
  floor : ∀ a, ∀ j ∈ P.H, (1-2*(e:ℝ))*clearance P.X y a j ≤ roomOn P z a j

def FitsPath (i : ι) (p : Place) : Prop :=
  trial.right p.2 ≤ P.r ∧ ∀ j ∈ P.marks i, trial.right p.2 ≤ roomOn P z p.1 j

variable {P z} {y : ι → ℝ} {i j : ι}

theorem divide (hy : P.X.Fits P.s y) : ∃ z, Divided P z y := by
  classical
  have h (j : ι) (hj : j ∈ P.H) :
      ∃ c, trial.offered (P.residual j) c ∧
        (1-2*(e:ℝ))*y j ≤ trial.split (P.residual j) c ∧
        (1-2*(e:ℝ))*((P.residual j:ℝ)-y j) ≤ (P.residual j:ℝ)-trial.split (P.residual j) c := by
    have hs := (Classes.mem_tall hj).1
    have h₁ : y j ≤ (P.residual j:ℝ) := by
      rw [Classes.residual,Rat.cast_sub]
      linarith [hy.top j hs]
    exact trial.rounded (hy.bottom j hs) h₁
  let z (j : ι) : Choice := if hj : j ∈ P.H then (h j hj).choose else ⟨0,Nat.zero_lt_succ _⟩
  have hz (j : ι) (hj : j ∈ P.H) : z j = (h j hj).choose := dite_eq_left hj
  refine ⟨z,fun j hj => by rw [hz j hj]; exact (h j hj).choose_spec.1,?_⟩
  intro a j hj
  cases a
  · simp only [clearance,roomOn,Bool.false_eq_true,ite_false,hz j hj]
    exact (h j hj).choose_spec.2.1
  · simp only [clearance,roomOn,ite_true,hz j hj,Rat.cast_sub]
    have hc := (h j hj).choose_spec.2.2
    rw [← show (P.residual j:ℝ) - y j = (P.X.capacity:ℝ)-y j-P.X.height j by
      rw [Classes.residual,Rat.cast_sub]; ring]
    exact hc

theorem Divided.minimum (hz : Divided P z y) (a : Bool) (hj : j ∈ P.H) :
    e*P.residual j/2 ≤ roomOn P z a j := by
  cases a
  · exact (hz.allowed j hj).1
  · exact (hz.allowed j hj).2

theorem side (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) (hi : i ∈ P.near) :
    ∃ a : Bool, 0 ≤ inward P.X y a i ∧ inward P.X y a i ≤ P.room i ∧
      ∀ j ∈ P.marks i, inward P.X y a i ≤ clearance P.X y a j := by
  have hs := (Classes.mem_rest (mem_filter.mp (mem_filter.mp hi).1).1).1
  have hpos := P.X.height_pos i
  rcases Classes.fixed_side hy hr hi with ⟨h,h'⟩|⟨h,h'⟩
  · refine ⟨false,(inward_fits hy false).bottom i hs,?_,?_⟩
    · change y i ≤ _
      unfold Classes.lower at h
      linarith
    · intro j hj
      change y i ≤ y j
      exact (le_add_of_nonneg_right hpos.le).trans (h' j hj)
  · refine ⟨true,(inward_fits hy true).bottom i hs,?_,?_⟩
    · change (P.X.capacity:ℝ)-y i-P.X.height i ≤ _
      unfold Classes.upper at h
      linarith
    · intro j hj
      change (P.X.capacity:ℝ)-y i-P.X.height i ≤ (P.X.capacity:ℝ)-y j-P.X.height j
      linarith [h' j hj]

theorem place_at (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (hz : Divided P z y) (hi : i ∈ P.S) :
    ∃ p, UsesAt P.τ P.X y P.room i p ∧ FitsPath P z i p := by
  obtain ⟨hn,hh⟩ := mem_filter.mp hi
  obtain ⟨hlo,hup⟩ := Classes.room_bounds hy hn
  have hs := (P.X.pos i).trans_le hlo
  obtain ⟨a,hb,hu,h⟩ := side hy hr hn
  obtain ⟨c,hc⟩ := trial.locate hs hb hu
  refine ⟨(a,c),⟨hs,le_of_not_gt hh,hc⟩,(hc.below hu hs.le).trans hup,?_⟩
  intro j hj
  have hm : P.room i ≤ P.residual j := by
    unfold Classes.room
    rw [dite_eq_left (show (P.marks i).Nonempty from ⟨j,hj⟩)]
    exact inf'_le _ hj
  have htall := (mem_filter.mp hj).1
  apply hc.accessible (h j hj) _ (hz.floor a j htall)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm trial.pos.le)
    (by norm_num : (0:ℚ) ≤ 2)).trans (hz.minimum a htall)

theorem place (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (ht : P.τ = σ) (hz : Divided P z y) (hi : i ∈ P.S) :
    ∃ p, Uses P.X y P.room i p ∧ FitsPath P z i p := by
  have h := place_at hy hr hz hi
  rw [ht] at h
  exact h

end SAP.Tiny
