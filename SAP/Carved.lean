/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Ink

@[expose] public section

/-! A real dissection need only supply a bounded description of each disk,
disjoint interiors and avoidance of isolated segments on the frontiers.
The table aggregates the parent and child lists in one transition. -/
namespace SAP.Contact.Drawing
open Dissection Finset
noncomputable section
open scoped Classical

variable {α : Type} (R : α → Set Point) (iso : Finset α)

def Avoids (P : Set Point) := ∀ e ∈ iso, Disjoint (R e) (frontier P)

inductive Carved (k B D : ℕ) : Set Point → Prop where
  | leaf (P : Set Point) (rep : Outline P k B) (safe : Avoids R iso P)
      (one : ∀ i ∈ iso, ∀ j ∈ iso, R i ⊆ interior P → R j ⊆ interior P → i = j) :
      Carved k B D P
  | step (P : Set Point) (U : Finset (Set Point)) (rep : Outline P k B)
      (safe : Avoids R iso P) (size : U.card ≤ D) (divide : Division P U)
      (sub : ∀ Q ∈ U, Carved k B D Q) : Carved k B D P

variable {R iso} {k B D : ℕ} {P : Set Point}

theorem Carved.root (h : Carved R iso k B D P) :
    Nonempty (Outline P k B) ∧ Avoids R iso P := by
  cases h with
  | leaf _ r s _ => exact ⟨⟨r⟩,s⟩
  | step _ _ r s _ _ _ => exact ⟨⟨r⟩,s⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    {L : List (Place X)} {tag : ι ↪ Fin (Fintype.card ι)} {F J : Finset (Items X)}
    (I : Ink L tag F) (f : Axis)

def Lists (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι)) (J : Finset (Items X))
    (f : Axis) (B : ℕ) (U : Finset (Set Point)) :=
  ∃ ws : List Wall, ws.length ≤ U.card*B ∧ (∀ w ∈ ws, wallSafe L tag J w) ∧
    ∀ Q ∈ U, ∀ i ∈ (disk L tag f Q).boundary, ∃ w ∈ ws, hits L tag w i

theorem Ink.gather (sub : J ⊆ F) (U : Finset (Set Point))
    (h : ∀ Q ∈ U, Nonempty (Outline Q k B) ∧ Avoids (I.region f) J Q) :
    Lists L tag J f B U := by
  induction U using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,by simp⟩
  | @insert Q U hn ih =>
    obtain ⟨ws,hl,hw,hb⟩ := ih (fun A ha => h _ (mem_insert_of_mem ha))
    obtain ⟨⟨r⟩,safe⟩ := h Q (mem_insert_self _ _)
    let more := r.walls.map (f.wall I.coords)
    refine ⟨more ++ ws,?_,?_,?_⟩
    · rw [List.length_append,card_insert_of_notMem hn,add_mul,one_mul,add_comm]
      exact Nat.add_le_add hl (by simpa [more] using r.cost)
    · intro w ha
      rcases List.mem_append.mp ha with hm|hm
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
        intro e he x y hx hy
        have hE : (I.win e).ends ⊆ I.coords :=
          fun a ha => mem_union_right _ (mem_biUnion.mpr ⟨_,sub he,ha⟩)
        obtain ⟨z,hz,hz'⟩ := (f.wall_hit I.coords (r.flat _ hb) hE).mp
          ⟨x,y,hx,(I.on _ (sub he) _ _).mp hy⟩
        exact Set.disjoint_left.mp (safe e he) hz' ((r.edge z).mpr ⟨b,hb,hz⟩)
      · exact hw _ hm
    · intro A ha i hi
      rcases mem_insert.mp ha with rfl|ha
      · obtain ⟨w,hm,hit⟩ := (r.walls_hit tag f I.sub).mp hi
        exact ⟨w,List.mem_append_left _ hm,hit⟩
      · obtain ⟨w,hm,hit⟩ := hb _ ha i hi
        exact ⟨w,List.mem_append_right _ hm,hit⟩

end
end SAP.Contact.Drawing
