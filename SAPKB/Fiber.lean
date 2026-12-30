/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.Rows

@[expose] public section

namespace SAP.Contact.Grid.Rows
open Finset Lax610153.CellGrid Lax610153.TriangleGrid
open scoped Classical
variable {β : Type} {A : Rows β} {f : Site → β}
    (ok : ∀ p ∈ board A.a A.b, A.Mark p (f p))
include ok

theorem fiber (i : β) :
    Linked neighbor ((board A.a A.b).filter (fun p => f p = i)) := by
  intro P step
  let S := (board A.a A.b).filter (fun p => f p = i)
  obtain ⟨hl,_,hr,hd,hu⟩ := A.bounds i
  have move : ∀ p ∈ S, P (A.l i,A.y i) ↔ P p := by
    rintro ⟨x,y⟩ h
    obtain ⟨hp,he⟩ := mem_filter.mp h
    have g : A.Mark (x,y) i := he ▸ ok _ hp
    obtain ⟨hx,hr'⟩ := g.live
    have hy : A.y i ≤ y := g.low
    have my : y ≤ A.b := (mem.mp hp).2.2
    have add (p : Site) (h : p ∈ board A.a A.b) (m : A.Mark p i) : p ∈ S :=
      mem_filter.mpr ⟨h,label ok h m⟩
    have row (t) (l : A.l i ≤ t) (r : t ≤ x) : (t,A.y i) ∈ S :=
      add _ (mem.mpr ⟨⟨hl.trans l,r.trans (hr'.trans hr)⟩,hd,hu⟩) (A.spine ⟨l,r.trans hr'⟩)
    have col (t) (l : A.y i ≤ t) (r : t ≤ y) : (x,t) ∈ S :=
      add _ (mem.mpr ⟨(mem.mp hp).1,hd.trans l,r.trans my⟩)
        ⟨g.live,l,fun j hj h => g.best j hj (le_trans h r)⟩
    apply Iff.trans (b := P (x,A.y i))
    · exact line (fun t => P (t,A.y i)) hx fun t l r =>
        step _ (row t l r.le) _ (row (t+1) (by omega) (by omega)) (Or.inl rfl)
    · exact line (fun t => P (x,t)) hy fun t l r =>
        step _ (col t l r.le) _ (col (t+1) (by omega) (by omega)) (Or.inr (Or.inl rfl))
  exact fun _ hp _ hq => (move _ hp).symm.trans (move _ hq)

theorem adjacent {i j : β} {x : ℤ} (hi : A.Live i x) (hj : A.Live j x)
    (lt : A.y i < A.y j) (con : ∀ k, A.Live k x → A.y i < A.y k → A.y k < A.y j → False) :
    (graph A.a A.b f).Adj i j := by
  obtain ⟨hl,_,hr,hd,_⟩ := A.bounds i
  have xx := And.intro (hl.trans hi.1) (hi.2.trans hr)
  have hy := (A.bounds j).2.2.2
  have hp : (x,A.y j-1) ∈ board A.a A.b := mem.mpr ⟨xx,by omega⟩
  have hq : (x,A.y j) ∈ board A.a A.b := mem.mpr ⟨xx,hy⟩
  refine ⟨fun h => lt.ne (congrArg A.y h),_,hp,_,hq,label ok hp ?_,
    label ok hq (A.spine hj),Or.inr (Or.inl (by simp [north]))⟩
  refine ⟨hi,show A.y i ≤ A.y j-1 by omega,?_⟩
  intro k hk he
  exact le_of_not_gt fun h => con k hk h (lt_of_le_of_lt he (sub_lt_self _ (by decide)))

end SAP.Contact.Grid.Rows
