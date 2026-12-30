/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerPriorities

@[expose] public section

/-!
Competitors of the ceiling request share a slot at which a witness bounds their total height.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Event
variable {E : Event Q c} {i j k A B : ι}

theorem ceiling_competition (hi : E.LocalCeiling i) (u : Finset ι)
    (hu : ∀ j ∈ u, E.LocalCeiling j ∧ E.Near i j ∧ E.priority j ≤ E.priority i) :
    u.sum Q.X.height ≤ E.target i := by
  rw [hi.eq]
  have hs : u ⊆ Q.S := fun j hj => (hu j hj).1.small
  by_cases h : E.L.l i ≤ E.L.l (Q.wall c i)
  · apply Data.left_load hi.pos.le hs (t := E.L.l (Q.wall c i)) (L := E.L)
    · intro j hj
      obtain ⟨hl,hm,hp⟩ := hu j hj
      refine ⟨(hi.early h hl hm hp).1,?_⟩
      rw [hi.common hl hm]
      exact hl.last.1
    intro j hj
    obtain ⟨hl,hm,hp⟩ := hu j hj
    obtain ⟨he,hw⟩ := hi.early h hl hm hp
    rw [hi.common hl hm] at he ⊢
    obtain ⟨p,hp,hj',ht⟩ := hl.before he
    exact ⟨p,hp,hj',ht.increase hw⟩
  obtain ⟨j,hj,he⟩ := Data.marked_min hi.tall hi.rise.2.2.1 (le_of_not_ge h)
    hi.last.2 (hi.large.small hi.rise.1)
  apply (hj.probe E.floor).increase he.le u hs
  intro k hk
  obtain ⟨hl,hm,hp⟩ := hu k hk
  exact hi.late h hl hm hp

end Event
end
end SAP.Quantitative.Owner
