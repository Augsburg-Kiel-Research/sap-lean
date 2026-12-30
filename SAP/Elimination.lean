/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Centered

@[expose] public section

/-! A perfect elimination order is read from the root outwards. The
earlier neighbors of a vertex form a clique. Removing such a vertex
preserves connectivity of the other vertices of a connected set. -/
namespace SAP.Contact
open Finset
open scoped Classical
variable {α : Type} (R : α → α → Prop) (s : Finset α) (r : α → ℕ)

noncomputable def earlier (v : α) := s.filter (fun u => R u v ∧ r u < r v)

structure OrderWidth (k : ℕ) : Prop where
  symm : ∀ a ∈ s, ∀ b ∈ s, R a b → R b a
  inj : Set.InjOn r (s : Set α)
  bound : ∀ v ∈ s, (earlier R s r v).card ≤ k
  clique : ∀ v ∈ s, ∀ a ∈ earlier R s r v, ∀ b ∈ earlier R s r v, a ≠ b → R a b

variable {R s r} {k : ℕ} {t : Finset α} {v : α}

theorem earlier_sub (h : t ⊆ s) : earlier R t r v ⊆ earlier R s r v := by
  intro i hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h hi,hp⟩

theorem OrderWidth.restrict (o : OrderWidth R s r k) (h : t ⊆ s) :
    OrderWidth R t r k :=
  ⟨fun a ha b hb => o.symm a (h ha) b (h hb),fun _ ha _ hb => o.inj (h ha) (h hb),
    fun _ hi => (card_le_card (earlier_sub h)).trans (o.bound _ (h hi)),
    fun _ hi a ha b hb => o.clique _ (h hi) a (earlier_sub h ha) b (earlier_sub h hb)⟩

theorem OrderWidth.peel [DecidableEq α] (o : OrderWidth R s r k) (con : Linked R s)
    (hv : v ∈ s) (maximal : ∀ i ∈ s, R i v → r i ≤ r v) :
    Linked R (s.erase v) := by
  intro p hp a ha b hb
  let q (x : α) := if x = v then ∃ u ∈ earlier R s r v, p u else p x
  have move (x) (hx : x ∈ s) (e : R x v) (ne : x ≠ v) : p x ↔ q v := by
    have mem : x ∈ earlier R s r v := mem_filter.mpr
      ⟨hx,e,(maximal _ hx e).lt_of_ne (fun h => ne (o.inj hx hv h))⟩
    simp only [q,ite_true]
    constructor
    · exact fun h => ⟨_,mem,h⟩
    · rintro ⟨u,hu,pu⟩
      by_cases eq : x = u
      · exact eq.symm ▸ pu
      have ue := mem_filter.mp hu
      exact (hp _ (mem_erase.mpr ⟨ne,hx⟩)
        _ (mem_erase.mpr ⟨fun h => ue.2.2.ne (congrArg r h),ue.1⟩)
        (o.clique _ hv _ mem _ hu eq)).mpr pu
  have agree (x) (hx : x ∈ s) (y) (hy : y ∈ s) (e : R x y) : q x ↔ q y := by
    by_cases h : x = v
    · subst x
      by_cases e' : y = v
      · rw [e']
      · exact (move _ hy (o.symm _ hv _ hy e) e').symm.trans (by simp [q,e'])
    by_cases h' : y = v
    · subst y
      exact (show q x ↔ p x by simp [q,h]).trans (move _ hx e h)
    simpa [q,h,h'] using hp _ (mem_erase.mpr ⟨h,hx⟩) _ (mem_erase.mpr ⟨h',hy⟩) e
  simpa [q,(mem_erase.mp ha).1,(mem_erase.mp hb).1] using
    con q agree _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb)

end SAP.Contact
