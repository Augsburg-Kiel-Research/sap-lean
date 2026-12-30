/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CutTree
public import SAP.CutCount

@[expose] public section

/-! The algorithm takes only a finite menu and candidate placements.
The tree, charges and isolated segments occur in the analysis alone. -/
namespace SAP.Dissection.Menu
open Finset
variable {α ι : Type} [DecidableEq α] [DecidableEq ι] {X : Instance ι}
    (M : Menu α) (c : Candidates X α) (p : Disk α)

def solve := c.optimize p.inside (M.states c.ok) (M.proposals c.ok)

theorem valid : X.Valid (M.solve c p) := c.optimize_valid _ _ _

theorem recover {s : Finset α} (legal : Legal c.ok s) (ids : ∀ i ∈ s, i ∈ M.ids)
    (root : s ⊆ p.inside) (t : M.Tree c.ok s p) :
    s.sum c.weight ≤ X.value (M.solve c p).tasks := by
  have hd := t.derive legal ids p.inside ∅ (empty_subset _)
  rw [inter_eq_left.mpr root,show index c.ok p ∅ = p.inside by simp [index]] at hd
  exact c.optimize_max _ _ _ hd

open Classical Payments in
theorem recover_paid {s : Finset α} (B : Bands α) (iso : Finset (Bands.Segment α))
    {γ : ℚ} (hg : 0 ≤ γ) (legal : Legal c.ok s) (ids : ∀ i ∈ s, i ∈ M.ids)
    (root : s ⊆ p.inside)
    (loss : (segments s B.pay \ iso).sum (cost s c.weight B.pay) ≤
      γ / 4 * (segments s B.pay).sum (cost s c.weight B.pay))
    (t : M.Tree c.ok (keep s B.pay iso) p) :
    (1-γ) * s.sum c.weight ≤ X.value (M.solve c p).tasks := by
  have hs : keep s B.pay iso ⊆ s := filter_subset _ _
  apply (profit s c.weight B.pay iso hg (fun i _ => X.profit_nonneg _)
    (fun i _ => B.at_most_four i) loss).trans
  exact M.recover c p (fun i hi j hj => legal i (hs hi) j (hs hj))
    (fun i hi => ids i (hs hi)) (hs.trans root) t

end SAP.Dissection.Menu
