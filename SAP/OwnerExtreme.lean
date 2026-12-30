/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerData

@[expose] public section

namespace SAP.Quantitative.Owner.Data
open Finset Price Tiny
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {A i j : ι}
    {t g : ℚ} {u : Finset ι}

def past (Q : Data ι) (t : ℚ) (A : ι) := Q.X.stop A ≤ t
def future (Q : Data ι) (t : ℚ) (A : ι) := t < Q.X.start A

theorem extreme (W : ι → ι) (hw : ∀ i ∈ u, W i ∈ Q.H ∧ Q.X.Meet i (W i))
    (ht : ∀ i ∈ u, Q.X.Active i t)
    (ne : u.Nonempty) (kind : (∀ i ∈ u, Q.past t (W i)) ∨
      (∀ i ∈ u, Q.X.Active (W i) t) ∨ (∀ i ∈ u, Q.future t (W i))) :
    ∃ k ∈ u, ∀ i ∈ u, W i ≠ W k → ∀ z, Q.X.Active (W k) z → Q.X.Active i z := by
  rcases kind with h|h|h
  · obtain ⟨k,hk,hmax⟩ := u.exists_max_image (fun i => Q.X.start (W i)) ne
    refine ⟨k,hk,fun i hi hn z hz => ?_⟩
    have le : Q.X.stop (W i) ≤ Q.X.start (W k) := by
      by_contra! hle
      exact hn (unique (hw _ hi).1 (hw _ hk).1 ⟨(hmax _ hi).trans_lt (Q.X.valid _),hle⟩)
    exact ⟨((hw _ hi).2.1.le.trans le).trans hz.1,(hz.2.le.trans (h _ hk)).trans_lt (ht i hi).2⟩
  · obtain ⟨k,hk⟩ := ne
    exact ⟨k,hk,fun i hi hn => (hn (unique (hw _ hi).1 (hw _ hk).1
      (Q.X.meet_of_active (h i hi) (h k hk)))).elim⟩
  · obtain ⟨k,hk,hmin⟩ := u.exists_min_image (fun i => Q.X.stop (W i)) ne
    refine ⟨k,hk,fun i hi hn z hz => ?_⟩
    have le : Q.X.stop (W k) ≤ Q.X.start (W i) := by
      by_contra! hle
      exact hn (unique (hw _ hi).1 (hw _ hk).1 ⟨hle,(Q.X.valid _).trans_le (hmin _ hi)⟩)
    exact ⟨(ht i hi).1.trans ((h _ hk).le.trans hz.1),hz.2.trans_le (le.trans (hw _ hi).2.2.le)⟩

end SAP.Quantitative.Owner.Data
