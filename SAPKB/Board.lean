/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LayerTrim
public import Lax610153Proofs.LayeredTiles

@[expose] public section

/-! A connected labelling of a rectangular integer grid supplies the
layering. Surplus edges and labels have no effect on the bound. -/
namespace SAP.Contact.Grid
open Finset SimpleGraph Lax610153.CellGrid Lax610153.TriangleGrid
open scoped Classical
variable {β : Type} {a b : ℤ}

theorem mem {x y : ℤ} : (x,y) ∈ board a b ↔ (1 ≤ x ∧ x ≤ a) ∧ (1 ≤ y ∧ y ≤ b) := by
  simp [board]

theorem symm {x y : Site} (e : neighbor x y) : neighbor y x := by
  unfold neighbor at *
  tauto

theorem line (P : ℤ → Prop) {x y : ℤ} (le : x ≤ y)
    (step : ∀ i, x ≤ i → i < y → (P i ↔ P (i+1))) : P x ↔ P y := by
  have move (t : ℕ) (hi : x+t ≤ y) : P x ↔ P (x+t) := by
    induction t with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact (ih (by omega)).trans (step _ (by omega) (by omega))
  have top := move (y-x).toNat (by omega)
  rwa [show x+((y-x).toNat:ℤ) = y by omega] at top

theorem joined {S : Finset Site} (h : Linked neighbor S) : linked S := by
  intro T ts ne neq
  by_contra! no
  have same (u) (hu : u ∈ S) (v) (hv : v ∈ S) (e : neighbor u v) :
      u ∈ T ↔ v ∈ T :=
    ⟨fun ht => Classical.byContradiction fun nt => no u ht v hv nt e,
      fun ht => Classical.byContradiction fun nt => no v ht u hu nt (symm e)⟩
  obtain ⟨p,hp⟩ := ne
  exact neq (Subset.antisymm ts fun i hi => (h (· ∈ T) same p (ts hp) i hi).mp hp)

theorem rectangle : Linked neighbor (board a b) := by
  intro P step
  have from_corner : ∀ p ∈ board a b, P (1,1) ↔ P p := by
    rintro ⟨x,y⟩ hp
    obtain ⟨⟨hx,xa⟩,⟨hy,yb⟩⟩ := mem.mp hp
    apply Iff.trans (b := P (x,1))
    · exact line (fun i => P (i,1)) hx fun i hi lt =>
        step _ (mem.mpr (by omega)) _ (mem.mpr (by omega)) (Or.inl rfl)
    · exact line (fun i => P (x,i)) hy fun i hi lt =>
        step _ (mem.mpr (by omega)) _ (mem.mpr (by omega)) (Or.inr (Or.inl rfl))
  exact fun _ hp _ hq => (from_corner _ hp).symm.trans (from_corner _ hq)

def graph (a b : ℤ) (f : Site → β) : SimpleGraph β where
  Adj i j := i ≠ j ∧ ∃ x ∈ board a b, ∃ y ∈ board a b, f x = i ∧ f y = j ∧ neighbor x y
  symm := ⟨by
    rintro i j ⟨ne,x,hx,y,hy,hi,hj,e⟩
    exact ⟨ne.symm,y,hy,x,hx,hj,hi,symm e⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem connected (f : Site → β) (all : ∀ i, ∃ x ∈ board a b, f x = i) :
    (graph a b f).Connected := by
  let G := graph a b f
  let _ : Nonempty β := ⟨f (1,1)⟩
  refine ⟨?_⟩
  intro i j
  obtain ⟨x,hx,rfl⟩ := all i
  obtain ⟨y,hy,rfl⟩ := all j
  refine (rectangle (fun p => G.Reachable (f x) (f p)) ?_ x hx y hy).mp (Reachable.refl _)
  intro p hp q hq e
  have pq : G.Reachable (f p) (f q) := by
    by_cases h : f p = f q
    · rw [h]
    · exact Adj.reachable (show G.Adj (f p) (f q) from ⟨h,p,hp,q,hq,rfl,rfl,e⟩)
  exact ⟨fun h => h.trans pq,fun h => h.trans pq.symm⟩

end SAP.Contact.Grid
