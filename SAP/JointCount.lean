/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointMeasures
public import SAP.CutCount

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

variable {R : Pins P y D a B} {U l u : Finset ι} {d : Bool} {w : ι → Bool}
    (h : Visible R U d w)

open Contact (large Place Listing flip reflect candidates)
open Contact.Drawing (bot top height center)
open Dissection
variable {L : List (Place P.X)} {t : Finset (Place P.X)} {p q : Place P.X}

variable (F : Drawing R U d w t L)

open Contact
open Contact.Drawing (positive middle vertical time)
variable {v : Place P.X} [Fintype ι] (tag : ι ↪ Fin (Fintype.card ι))

include F

variable {x : ℚ} {m : Span} {J : Finset (Screen.Segment (Place P.X))}
    {s : Finset (Place P.X)}

theorem Drawing.count (hs : s ⊆ t) (live : ∀ i ∈ s, (Time.body P.X i.val.1).Has x)
    {u l r : ℚ} (hu : 0 < u) (hw : l ≤ r) (ht : ∀ i ∈ s, u ≤ height i)
    (bounds : ∀ i ∈ s, l ≤ bot i ∧ top i ≤ r) :
    (s.card:ℚ)*u ≤ r-l := by
  refine count_stack s height (fun i => bot i-l) u _ hu (sub_nonneg.mpr hw) ht
    (fun i hi => sub_nonneg.mpr (bounds i hi).1) ?_ ?_
  · intro i hi
    have hh := (bounds i hi).2
    unfold top at hh
    linarith only [hh]
  · intro i hi j hj ne
    have hm := (Time.meet P.X i.val.1 j.val.1).mp ⟨x,live i hi,live j hj⟩
    have he : top i ≤ bot j ∨ top j ≤ bot i := (F.legal i (hs hi) j (hs hj) ne).2 hm
    unfold top at he
    rcases he with h|h
    · exact .inl (by linarith only [h])
    · exact .inr (by linarith only [h])

theorem Drawing.count_large (hd : 0 < P.d)
    (hit : ∀ i ∈ s, (screen P D B t).Hit J x m i)
    (big : ∀ i ∈ s, P.d ≤ height i) : (s.card:ℚ) ≤ P.X.capacity/P.d := by
  apply (le_div_iff₀ hd).mpr
  simpa using F.count (s := s) (x := x) (fun _ hi => (hit _ hi).small)
    (fun _ hi => (hit _ hi).live) hd P.X.cap_pos.le big
    (fun i _ => ⟨Contact.Drawing.floor i,Contact.Drawing.ceiling i⟩)

theorem Drawing.count_old (safe : (screen P D B t).avoids J x m)
    (hit : ∀ i ∈ s, (screen P D B t).Hit J x m i) {c : Bool}
    (small : ∀ i ∈ s, i.val.1 ∈ edge P y D c) : (s.card:ℚ) ≤ 32 := by
  by_cases ne : s.Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image s height ne
    have hu := positive i
    have hs : s ⊆ t := fun _ h => (hit _ h).small
    have hv (j) (hj : j ∈ s) : (Time.body P.X j.val.1).Has x := (hit _ hj).live
    have hb (j) (hj : j ∈ s) : height j ≤ 16*height i := by
      by_contra! h
      exact Screen.Hit.avoid safe (hit i hi) (hit j hj) (.inl
        ⟨explicit (small _ hi),explicit (small _ hj),
        (upper_spec (small _ hi)).2.trans (upper_spec (small _ hj)).2.symm,h⟩)
    apply le_of_mul_le_mul_right _ hu
    by_cases h : c = a
    · subst c
      rw [← sub_zero (32*height i)]
      apply F.count hs hv hu (by positivity) hmin
      intro j hj
      refine ⟨Contact.Drawing.floor j,?_⟩
      unfold top
      linarith only [(F.lower (hs hj) (small j hj)).1,hb j hj,hu]
    · have eq : c = !a := by cases c <;> cases a <;> simp_all
      subst c
      have hh := F.count hs hv hu (l := P.X.capacity-32*height i) (r := P.X.capacity)
        (by linarith only [hu]) hmin (by
          intro j hj
          refine ⟨?_,Contact.Drawing.ceiling _⟩
          have hg := (F.upper (hs hj) (small j hj)).1
          unfold top at hg
          linarith only [hg,hb j hj,hu])
      linarith only [hh]
  · simp [not_nonempty_iff_eq_empty.mp ne]

end SAP.Joint
