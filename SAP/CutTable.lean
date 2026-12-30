/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Boundary

@[expose] public section

/-! Compile a finite list of proposed cuts. Malformed rules and references
to absent states are discarded. The resulting answer is always feasible,
even for an incomplete or erroneous list of geometric representatives. -/
namespace SAP.Dissection
open Finset
variable {α ι : Type} [DecidableEq α]

local instance instLegal (ok : α → α → Prop) [DecidableRel ok] (s : Region α) :
    Decidable (Legal ok s) := by unfold Legal; infer_instance

local instance instCross (ok : α → α → Prop) [DecidableRel ok] (s t : Region α) :
    Decidable (Cross ok s t) := by unfold Cross; infer_instance

def permitted (ok : α → α → Prop) [DecidableRel ok] (states : List (Region α))
    (A : Region α) (r : Rule α) :=
  decide (r.fixed ⊆ A ∧ Legal ok r.fixed ∧
    (∀ B ∈ r.children, B ⊆ A ∧ B ∈ states ∧ Cross ok r.fixed B) ∧
    ∀ B ∈ r.children, ∀ C ∈ r.children, B ≠ C → Cross ok B C)

theorem permitted_iff {ok : α → α → Prop} [DecidableRel ok] {states : List (Region α)}
    {A : Region α} {r : Rule α} :
    permitted ok states A r ↔ Sound ok A r ∧ ∀ B ∈ r.children, B ∈ states := by
  rw [permitted,decide_eq_true_eq]
  constructor
  · rintro ⟨hf,hu,hc,ha⟩
    exact ⟨⟨hf,hu,fun B hb => (hc B hb).1,fun B hb => (hc B hb).2.2,ha⟩,
      fun B hb => (hc B hb).2.1⟩
  · rintro ⟨hr,h⟩
    exact ⟨hr.here,hr.valid,fun B hb => ⟨hr.inside B hb,h B hb,hr.clear B hb⟩,hr.apart⟩

abbrev Proposals (α : Type) := List (Region α × Rule α)

def compile (ok : α → α → Prop) [DecidableRel ok] (states : List (Region α))
    (ps : Proposals α) (A : Region α) :=
  (ps.filter (fun p => decide (p.1 = A) && permitted ok states A p.2)).map Prod.snd

variable {ok : α → α → Prop} [DecidableRel ok] {states : List (Region α)} {ps : Proposals α}

theorem mem_compile {A : Region α} {r : Rule α} :
    r ∈ compile ok states ps A ↔
      (A,r) ∈ ps ∧ Sound ok A r ∧ ∀ B ∈ r.children, B ∈ states := by
  constructor
  · intro hm
    obtain ⟨⟨A',r'⟩,hp,he⟩ := List.mem_map.mp hm
    obtain ⟨h,h'⟩ := List.mem_filter.mp hp
    obtain ⟨eq,hg⟩ := Bool.and_eq_true_iff.mp h'
    change r' = r at he
    have e : A' = A := of_decide_eq_true eq
    subst r' A'
    exact ⟨h,permitted_iff.mp hg⟩
  · rintro ⟨h,hr⟩
    exact List.mem_map.mpr ⟨(A,r),List.mem_filter.mpr ⟨h,
      Bool.and_eq_true_iff.mpr ⟨by simp,permitted_iff.mpr hr⟩⟩,rfl⟩

theorem compiled (sym : ∀ i j, ok i j → ok j i) :
    System ok states (compile ok states ps) :=
  ⟨sym,fun _ _ _ h => (mem_compile.mp h).2.1,fun _ _ _ h => (mem_compile.mp h).2.2⟩

theorem length_compile (ok : α → α → Prop) [DecidableRel ok] (states : List (Region α))
    (ps : Proposals α) (A : Region α) : (compile ok states ps A).length ≤ ps.length := by
  rw [compile,List.length_map]
  exact List.length_filter_le _ _

namespace Candidates
variable [DecidableEq ι] {X : Instance ι} (c : Candidates X α) (root : Region α)
    (states : List (Region α)) (ps : Proposals α)

def optimize := c.run (root::states) (compile c.ok (root::states) ps) root

theorem optimize_valid : X.Valid (c.optimize root states ps) :=
  (c.run_spec (compiled c.symm) List.mem_cons_self).1

theorem optimize_max {s : Finset α} (d : Derives (compile c.ok (root::states) ps) root s) :
    s.sum c.weight ≤ X.value (c.optimize root states ps).tasks :=
  (c.run_spec (compiled c.symm) List.mem_cons_self).2 s d

end Candidates
end SAP.Dissection
