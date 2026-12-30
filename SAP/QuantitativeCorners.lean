/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeCaps
public import SAP.Dissection

@[expose] public section

/-!
# Exact dissection for a fixed slack profile

In ceiling coordinates each rectangle has bottom at its bottleneck
and top at the bottleneck minus its height. Choose a rectangle of
minimum top coordinate. Its witness time separates all other chosen
rectangles into two independent sets. Each side remembers only its
nearest pivot because the two one-sided constraints are transitive.
-/
namespace SAP.Quantitative.Rows.Profile.Corners
open Finset Dissection
variable {ι : Type} (X : Instance ι) (rows : Answer ι)

def OK (i j : ι) : Prop :=
  X.Meet i j → width X rows i ≤ slackLeft X rows j ∨ width X rows j ≤ slackLeft X rows i

def Before (i j : ι) : Prop :=
  X.stop j ≤ witness X rows i ∧ slackLeft X rows i ≤ slackLeft X rows j ∧
  (X.start i < X.stop j → width X rows i ≤ slackLeft X rows j)

def After (i j : ι) : Prop :=
  witness X rows i ≤ X.start j ∧ slackLeft X rows i ≤ slackLeft X rows j ∧
  (X.start j < X.stop i → width X rows i ≤ slackLeft X rows j)

instance (i j : ι) : Decidable (Before X rows i j) := by unfold Before; infer_instance

instance (i j : ι) : Decidable (After X rows i j) := by unfold After; infer_instance

variable {X rows} {i j k : ι}

theorem symm (i j : ι) (h : OK X rows i j) : OK X rows j i :=
  fun hm => (h (X.meet_symm hm)).symm

theorem Before.trans (h : Before X rows i j) (g : Before X rows j k) : Before X rows i k := by
  have he := g.1.trans_lt (witness_active X rows j).2
  exact ⟨he.le.trans h.1,h.2.1.trans g.2.1,fun t => (h.2.2 (t.trans he)).trans g.2.1⟩

theorem After.trans (h : After X rows i j) (g : After X rows j k) : After X rows i k := by
  have he := (witness_active X rows j).1.trans g.1
  exact ⟨h.1.trans he,h.2.1.trans g.2.1,fun t => (h.2.2 (he.trans_lt t)).trans g.2.1⟩

theorem Before.clear (h : Before X rows i j) : i ≠ j ∧ OK X rows i j := by
  refine ⟨?_,fun hm => Or.inl (h.2.2 hm.1)⟩
  rintro rfl
  exact (witness_active X rows _).2.not_ge h.1

theorem After.clear (h : After X rows i j) : i ≠ j ∧ OK X rows i j := by
  refine ⟨?_,fun hm => Or.inl (h.2.2 hm.2)⟩
  rintro rfl
  exact (sub_lt_self _ (X.pos _)).not_ge (h.2.2 (X.valid _))

theorem apart (h : Before X rows i j) (g : After X rows i k) : j ≠ k ∧ OK X rows j k := by
  have ht := h.1.trans g.1
  exact ⟨fun e => (X.valid j).not_ge (e.symm ▸ ht),fun hm => (hm.2.not_ge ht).elim⟩

theorem partition (h : OK X rows i j) (he : slackLeft X rows i ≤ slackLeft X rows j) :
    Before X rows i j ∨ After X rows i j := by
  have hh : X.Meet i j → width X rows i ≤ slackLeft X rows j :=
    fun m => (h m).resolve_right (fun k => (sub_lt_self _ (X.pos j)).not_ge (k.trans he))
  have hi := witness_active X rows i
  by_cases ht : X.stop j ≤ witness X rows i
  · exact Or.inl ⟨ht,he,fun m => hh ⟨m,((X.valid j).trans_le ht).trans hi.2⟩⟩
  have ht' := lt_of_not_ge ht
  by_cases ht : witness X rows i ≤ X.start j
  · exact Or.inr ⟨ht,he,fun m => hh ⟨hi.1.trans_lt ht',m⟩⟩
  have hj : X.Active j (witness X rows i) := ⟨(lt_of_not_ge ht).le,ht'⟩
  have hl := (width_slack X rows j _ hj).trans_eq (witness_eq X rows i)
  exact False.elim ((sub_lt_self _ (X.pos j)).not_ge (hl.trans (hh (X.meet_of_active hi hj))))

end SAP.Quantitative.Rows.Profile.Corners
