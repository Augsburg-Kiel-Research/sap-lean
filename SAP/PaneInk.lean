/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PaneDivision

@[expose] public section

namespace SAP.Contact.Drawing.Pane
open Dissection Finset
noncomputable section
open scoped Classical

variable {α : Type} [DecidableEq α] {β : Type}
    (L : List α) (F : α → Pane) (win : β → Window) (J : Finset β) (f : Axis)

def wallSafe (w : Wall) := ∀ e ∈ J, ∀ x y, w.on x y → ¬(win e).on x y

def Lists (B : ℕ) (U : Finset (Set Point)) :=
  ∃ ws : List Wall, ws.length ≤ U.card*B ∧ (∀ w ∈ ws, wallSafe win J w) ∧
    ∀ Q ∈ U, ∀ i ∈ (disk L F f Q).boundary, ∃ w ∈ ws, hits L F w i

variable {k B : ℕ}

theorem gather (U : Finset (Set Point))
    (h : ∀ Q ∈ U, Nonempty (Outline Q k B) ∧ Avoids (fun e => (f.cell (win e)).box) J Q) :
    Lists L F win J f B U := by
  let E := coords L F ∪ J.biUnion (fun e => (win e).ends)
  induction U using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,by simp⟩
  | @insert Q U hn ih =>
    obtain ⟨ws,hl,hw,hb⟩ := ih (fun A ha => h _ (mem_insert_of_mem ha))
    obtain ⟨⟨r⟩,safe⟩ := h Q (mem_insert_self _ _)
    let more := r.walls.map (f.wall E)
    refine ⟨more ++ ws,?_,?_,?_⟩
    · rw [List.length_append,card_insert_of_notMem hn,add_mul,one_mul,add_comm]
      exact Nat.add_le_add hl (by simpa [more] using r.cost)
    · intro w ha
      rcases List.mem_append.mp ha with hm|hm
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
        intro e he x y hx hy
        have hE : (win e).ends ⊆ E :=
          fun a ha => mem_union_right _ (mem_biUnion.mpr ⟨_,he,ha⟩)
        obtain ⟨z,hz,hz'⟩ := (f.wall_hit E (r.flat _ hb) hE).mp
          ⟨x,y,hx,hy⟩
        exact Set.disjoint_left.mp (safe e he) hz' ((r.edge z).mpr ⟨b,hb,hz⟩)
      · exact hw _ hm
    · intro A ha i hi
      rcases mem_insert.mp ha with rfl|ha
      · obtain ⟨w,hm,hit⟩ := (walls_hit F f r (show coords L F ⊆ E from subset_union_left)).mp hi
        exact ⟨w,List.mem_append_left _ hm,hit⟩
      · obtain ⟨w,hm,hit⟩ := hb _ ha i hi
        exact ⟨w,List.mem_append_right _ hm,hit⟩

end
end SAP.Contact.Drawing.Pane
