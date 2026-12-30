/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointScene

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

namespace Scene
open scoped Classical
variable {X : Instance ι} {V : Finset ι} {y : ι → ℝ} {K : ℝ}
    {R : Scene X V y K} {i j k : ι}

theorem opposed (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V)
    (l : R.Bad false i j) (u : R.Bad true i k) :
    R.trace.left i k = !R.trace.left i j := by
  obtain ⟨hl,hu⟩ := apart hi hj hk l u
  change decide (R.t k < R.t i) = !decide (R.t j < R.t i)
  by_cases hh : R.t j < R.t i
  · have h : ¬R.t k < R.t i := by
      intro ht
      rcases le_total (R.t j) (R.t k) with he|he
      · exact hu (interval (R.here _ hj) l.1.live he ht.le)
      · exact hl (interval (R.here _ hk) u.1.live he hh.le)
    simp [hh,h]
  · have ht : R.t k < R.t i := by
      by_contra! h
      rcases le_total (R.t j) (R.t k) with he|he
      · exact hl (interval u.1.live (R.here _ hk) (le_of_not_gt hh) he)
      · exact hu (interval l.1.live (R.here _ hj) h he)
    simp [hh,ht]

theorem switch (hj : j ∈ V) (hk : k ∈ V)
    (l : R.Bad false i j) (u : R.Bad true j k)
    (e : R.trace.left j k = !R.trace.left i j) :
    X.Active k (R.t i) ∧ R.trace.left i k = !R.trace.left i j := by
  have hn := u.1.out hj hk
  change decide (R.t k < R.t j) = !decide (R.t j < R.t i) at e
  change _ ∧ decide (R.t k < R.t i) = !decide (R.t j < R.t i)
  by_cases ht : R.t j < R.t i
  · have he : ¬R.t k < R.t j := by simpa [ht] using e
    have hu : R.t i < R.t k := lt_of_not_ge fun h =>
      hn (interval (R.here _ hj) l.1.live (le_of_not_gt he) h)
    exact ⟨interval u.1.live (R.here _ hk) ht.le hu.le,by simp [ht,hu.not_gt]⟩
  · have he : R.t k < R.t j := by simpa [ht] using e
    have hu : R.t k < R.t i := lt_of_not_ge fun h =>
      hn (interval l.1.live (R.here _ hj) h he.le)
    exact ⟨interval (R.here _ hk) u.1.live hu.le (le_of_not_gt ht),by simp [ht,hu]⟩

theorem ordered (R : Scene X V y K) : R.trace.Ordered V := by
  refine ⟨fun _ hi _ hj _ hk l u => opposed (R := R) hi hj hk l u,?_⟩
  intro i hi j hj k hk l u e
  change R.Bad false i j at l
  change R.Bad true j k at u
  obtain ⟨ha,hb⟩ := switch hj hk l u e
  have above : y j + X.height j ≤ y k := u.2
  have ht := l.1.below hj hk l.2 u.1.live
  have ne : k ≠ i := by
    rintro rfl
    exact (lt_irrefl _ ht)
  have he := (R.fits.sep _ hk _ hi ne (X.meet_of_active ha (R.here i hi))).resolve_right
    (by intro h; linarith only [ht,h,X.height_pos k])
  refine ⟨⟨⟨ha,?_,?_⟩,he⟩,hb⟩
  · linarith only [l.1.inside,above,X.height_pos j]
  · have hh := le_mul_of_one_le_left (X.height_pos j).le R.unit
    linarith only [u.1.tiny,l.1.tiny,hh,X.height_pos j]

end Scene
end SAP.Joint
