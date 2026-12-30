/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.Board

@[expose] public section

namespace SAP.Contact.Grid
open Finset SimpleGraph Lax610153.CellGrid Lax610153.TriangleGrid
open scoped Classical
variable {α β : Type} {s : Finset α} {R : α → α → Prop} {a b : ℤ}

theorem pull [Finite β] (ha : 0 < a) (hb : 0 < b) (f : Site → β)
    (all : ∀ i, ∃ p ∈ board a b, f p = i)
    (con : ∀ i, Linked neighbor ((board a b).filter (fun p => f p = i)))
    (e : α → β) (inj : Set.InjOn e ↑s)
    (sub : ∀ i j, R i j → i ∈ s ∧ j ∈ s ∧ (graph a b f).Adj (e i) (e j)) :
    Nonempty (Layering R s) := by
  obtain ⟨N,T,B,d,fin,tr,occ,step,thin⟩ :=
    Lax610153Proofs.layered_grid_bags (graph a b f) ha hb f
      (fun i => ⟨by obtain ⟨p,hp,h⟩ := all i; exact ⟨p,mem_filter.mpr ⟨hp,h⟩⟩,
        joined (con i)⟩) (fun _ _ h => h.2) (f (1,1)) (connected f all)
  let bag := fun x => s.filter fun i => e i ∈ B x
  have mem (x) (i) (hi : i ∈ s) : i ∈ bag x ↔ e i ∈ B x :=
    mem_filter.trans (and_iff_right hi)
  refine ⟨⟨N,fin,T,tr.tree,bag,d ∘ e,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    obtain ⟨x,hx⟩ := occ (e i)
    exact ⟨x,(mem _ _ hi).mpr hx⟩
  · intro i hi
    rw [show {x | i ∈ bag x} = {x | e i ∈ B x} from Set.ext fun x => mem x i hi]
    exact tr.connected (e i)
  · intro i j h
    obtain ⟨hi,hj,g⟩ := sub _ _ h
    obtain ⟨x,xi,xj⟩ := tr.covered g
    exact ⟨x,(mem _ _ hi).mpr xi,(mem _ _ hj).mpr xj⟩
  · intro i j h
    have g := (sub _ _ h).2.2
    exact ⟨step _ _ g,step _ _ g.symm⟩
  · intro x I
    refine le_trans (card_le_card_of_injOn e ?_ ?_) (thin x I)
    · intro i hi
      obtain ⟨hx,hd⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,hd⟩
    · exact inj.mono fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1

end SAP.Contact.Grid
