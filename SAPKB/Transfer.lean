/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CarvedPlan
public import SAP.TileOutline
public import Lax610153.Dissection
public import Lax610153Proofs.ChildBound

@[expose] public section

/-! Transfer an isolation tree of ranked boxes to the real segment
dissection used in SAP. A segment isolated in a sibling cannot meet
a child, even on its boundary. -/
namespace SAP.Contact.Drawing.KB
open Finset Lax610153.Ranking Lax610153.Regions Lax610153.Definitions
open Lax610153.Dissection Lax610153Proofs
noncomputable section
open scoped Classical

structure Regular : Prop where
  closed : ∀ {P}, IsRegion P → IsClosed P
  dense : ∀ {P}, IsRegion P → closure (interior P) = P
  axes : ∀ {P}, IsRegion P → ∃ X Y : Finset ℝ, X.card ≤ Lax610153.Regions.sides P ∧ Y.card ≤ Lax610153.Regions.sides P ∧
    ∀ p ∈ frontier P, p.1 ∈ X ∨ p.2 ∈ Y

variable {n W : ℕ} {B : Fin n → Box ℕ} {S : Family n} {P Q : Region}

theorem regular (t : Lax610153.Dissection.Isolates B W P S) : IsRegion P := by
  cases t with
  | leaf _ _ d _ _ _ => exact d.1
  | split _ _ _ d _ _ _ _ _ _ => exact d.1

theorem internal (t : Lax610153.Dissection.Isolates B W P S) : ∀ j ∈ S, closed (B j) ⊆ interior P := by
  induction t with
  | leaf P S d b a h => exact fun _ hj => (mem_filter.mp (h hj)).2
  | split P U T d ne sub cov apart budget next ih =>
    intro j hj
    obtain ⟨Q,hq,h⟩ := mem_biUnion.mp hj
    exact (ih Q hq j h).trans (interior_mono (sub Q hq))

theorem excludeOther (g : Regular) (hq : IsRegion Q) (h : Disjoint (interior P) (interior Q)) :
    Disjoint (interior P) Q := by
  have sub : interior Q ⊆ (interior P)ᶜ := fun _ hq hp => Set.disjoint_left.mp h hp hq
  have he := closure_minimal sub isOpen_interior.isClosed_compl
  rw [g.dense hq] at he
  exact Set.disjoint_left.mpr fun _ hp hq => he hq hp

variable {α : Type} {s : Finset α} {R : α → Set Point} {φ : Fin n → α}

def Present (s : Finset α) (R : α → Set Point) (φ : Fin n → α) (S : Family n) (P : Region) :=
  ∀ i ∈ s, ∀ z ∈ R i, z ∈ P → ∃ j ∈ S, φ j = i

theorem Present.safe (g : Regular) (t : Lax610153.Dissection.Isolates B W P S)
    (enc : ∀ j, R (φ j) ⊆ closed (B j)) (a : Present s R φ S P) : Avoids R s P := by
  intro i hi
  apply Set.disjoint_left.mpr
  intro z hz h
  obtain ⟨j,hj,rfl⟩ := a i hi z hz ((g.closed (regular t)).frontier_subset h)
  exact h.2 (internal t _ hj (enc _ hz))

theorem carved (g : Regular) (enc : ∀ j, R (φ j) ⊆ closed (B j))
    (ok : ∀ i ∈ s, (R i).Nonempty) (t : Lax610153.Dissection.Isolates B W P S) (a : Present s R φ S P)
    {b : Cell} (hb : P ⊆ b.core) :
    Carved R s ((W+2)^4) ((W+2)^8) (W+1) P := by
  have outline {Q} (h : IsRegion Q) (le : Lax610153.Regions.sides Q ≤ W) (sub : Q ⊆ b.core) :
      Nonempty (Outline Q ((W+2)^4) ((W+2)^8)) := by
    obtain ⟨X,Y,x,y,hxy⟩ := g.axes h
    exact Axes.outline (g.closed h) (g.dense h) sub hxy (x.trans le) (y.trans le)
  induction t with
  | leaf P S d budget small within =>
    obtain ⟨o⟩ := outline d.1 budget hb
    refine .leaf P o (a.safe g (.leaf P S d budget small within) enc) ?_
    intro i hi j hj u v
    obtain ⟨x,hx⟩ := ok _ hi
    obtain ⟨y,hy⟩ := ok _ hj
    obtain ⟨p,hp,rfl⟩ := a i hi x hx (interior_subset (u hx))
    obtain ⟨q,hq,rfl⟩ := a j hj y hy (interior_subset (v hy))
    exact congrArg φ (card_le_one.mp small p hp q hq)
  | split P U T d ne sub cov apart budget next ih =>
    have reg (Q) (hq : Q ∈ U) := regular (next Q hq)
    have num := child_count U reg
    obtain ⟨o⟩ := outline d.1 (by omega) hb
    have root : Lax610153.Dissection.Isolates B W P (U.biUnion T) :=
      .split P U T d ne sub cov apart budget next
    refine .step P U o (a.safe g root enc) (by omega)
      ⟨fun Q hq => g.closed (reg Q hq),sub,cov,apart⟩ ?_
    intro Q hq
    refine ih Q hq ?_ ((sub Q hq).trans hb)
    intro i hi z hz zh
    obtain ⟨j,hj,rfl⟩ := a i hi z hz (sub Q hq zh)
    obtain ⟨Q',hq',h⟩ := mem_biUnion.mp hj
    by_cases eq : Q' = Q
    · exact ⟨j,eq ▸ h,rfl⟩
    · exact (Set.disjoint_left.mp (excludeOther g (reg Q hq) (apart hq' hq eq))
        (internal (next Q' hq') _ h (enc j hz)) zh).elim

end
end SAP.Contact.Drawing.KB
