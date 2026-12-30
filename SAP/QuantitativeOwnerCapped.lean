/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerLargePlan

@[expose] public section

/-!
Small reservations when the surviving minimum is above the cap.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Event
variable {E : Event Q c} {i j k A B : ι}
variable {Z : Rack} {u : Finset ι}

def Above (E : Event Q c) (i : ι) := κ*Q.s i/3 ≤ E.w i

theorem small_band {d : Bool} (hu : E.layout.Good Z i)
    (hf : E.layout.Free i d (E.w i/50) (8/100 * E.w i)) :
    E.layout.Band i (E.w i) (2/100) (8/100) d := by
  have hw := Data.M_pos hu.1 E.floor
  change 0 < E.w i at hw
  refine ⟨?_,?_,?_,?_⟩
  · rw [show (2/100)*E.w i = E.w i/50 by ring]
    exact hf
  · change E.w i/2^55 ≤ _
    linarith only [hw]
  · change _ ≤ E.w i
    linarith only [hw]
  change E.w i ≤ _
  linarith only [hw]

theorem above_floor (hu : ∀ i ∈ u, E.layout.Good Z i)
    (hf : ∀ i ∈ u, E.Fall i ∧ E.Above i) :
    E.layout.Can Z u E.claim (fun _ => 4/1000) := by
  have hh := Data.by_peak (u := u) (fun _ hi => (hu _ hi).1)
    (s := E.w) (K := 3*2^20) (by norm_num)
    (fun _ hi => Data.M_pos (hu _ hi).1 E.floor) (by
      intro i hi
      have h := (hf i hi).2
      unfold Above κ at h
      linarith only [h])
  exact Layout.uniform (l := 2/100) (r := 8/100) (n := 140) (q := 59/1000) (rate := 795/1000)
    hu hh (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun i hi => (hf i hi).1.claim)
    (fun i hi => ⟨Q.a,small_band (hu _ hi) (hf i hi).1.free⟩)
    (fun _ => by norm_num)

theorem above_ceiling (hu : ∀ i ∈ u, E.layout.Good Z i)
    (hf : ∀ i ∈ u, E.Rise i ∧ E.Above i) :
    E.layout.Can Z u E.claim (fun _ => 4/1000) := by
  have hh := Data.by_peak (u := u) (fun _ hi => (hu _ hi).1)
    (s := Q.s) (K := 1) (by norm_num)
    (fun _ hi => (Data.boundsS (hu _ hi).1).1) (by simp)
  refine Layout.uniform (l := κ/100) (r := κ/40) (n := 140) (q := 14/1000*κ)
    (rate := 66/100) hu hh (by norm_num [κ]) (by norm_num [κ]) (by norm_num [κ])
    (by norm_num [κ]) (by norm_num [κ]) (by norm_num) (fun i hi => (hf i hi).1.claim)
    ?_ (fun _ => by norm_num [κ])
  intro i hi
  obtain ⟨hr,ha⟩ := hf i hi
  have he : E.w i ≤ Q.s i := Q.M_le _ _
  have hs := (Data.boundsS (hu _ hi).1).1
  refine ⟨!Q.a,?_,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact hr.capped ha
  · change E.w i/2^55 ≤ _
    unfold κ
    linarith only [hs,he]
  · change _ ≤ E.w i
    unfold Above κ at ha
    unfold κ
    linarith only [hs,ha]
  change E.w i ≤ _
  linarith only [hs,he]

end Event
end
end SAP.Quantitative.Owner
