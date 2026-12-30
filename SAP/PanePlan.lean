/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PaneInk

@[expose] public section

namespace SAP.Contact.Drawing.Pane
open Dissection Finset
noncomputable section
open scoped Classical

variable {α : Type} [DecidableEq α] {β : Type}
    (L : List α) (F : α → Pane) (win : β → Window) (J : Finset β)
    (key : α → β) (M : Menu α) (B : ℕ)

inductive Plan : Disk α → Prop where
  | node (p : Disk α) (ps : Finset (Disk α)) (ws : List Wall)
      (disk : p ∈ M.disks)
      (degree : ps.card ≤ M.degree)
      (complexity : ws.length ≤ B)
      (safe : ∀ w ∈ ws, wallSafe win J w)
      (boundary : ∀ i ∈ p.boundary, ∃ w ∈ ws, hits L F w i)
      (step : Split L F p ps)
      (cut : (∀ i ∈ p.inside, i ∉ ps.biUnion Disk.inside → ∃ w ∈ ws, hits L F w i) ∨
        (∀ i ∈ p.inside, ∀ j ∈ p.inside, key i ∈ J → key j ∈ J → i = j))
      (children : ∀ b ∈ ps, Plan b) : Plan p


variable {k B D cap : ℕ} {P : Set Point} (f : Axis)

theorem plan (inj : Function.Injective key)
    (post : ∀ i, key i ∈ J → win (key i) = (F i).post)
    (tree : Carved (fun e => (f.cell (win e)).box) J k B D P) :
    Plan L F win J key (menu L F k ((D+1)*B) cap D) ((D+1)*B) (disk L F f P) := by
  have within (i : α) (h : key i ∈ J) : (f.cell (win (key i))).box ⊆ picture F f i := by
    rw [post i h]
    exact Set.subset_union_right
  have rep {Q} (r : Outline Q k B) :
      disk L F f Q ∈ (menu L F k ((D+1)*B) cap D).disks := by
    obtain ⟨bs,ws,hb,hw,eq,hi⟩ := traced F f r
    exact present _ _ ⟨bs,ws,hb,hw.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),eq,hi⟩
  induction tree with
  | leaf P r safe one =>
    obtain ⟨ws,hl,hw,hb⟩ := gather L F win J f {P} (k := k) (B := B) (by
      intro A ha; rw [mem_singleton.mp ha]; exact ⟨⟨r⟩,safe⟩)
    refine .node _ ∅ ws (rep r) (by simp) (hl.trans (Nat.mul_le_mul_right _ (by simp)))
      hw (hb P (mem_singleton_self P)) ?_ (.inr ?_) (by simp)
    · constructor <;> simp
    · intro i hi j hj hi' hj'
      exact inj (one _ hi' _ hj'
        ((within i hi').trans ((inside_iff F f).mp hi).2)
        ((within j hj').trans ((inside_iff F f).mp hj).2))
  | step P U r safe size divide children ih =>
    obtain ⟨ws,hl,hw,hb⟩ := gather L F win J f (insert P U) (k := k) (B := B) (by
      intro A ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨⟨r⟩,safe⟩
      · exact (children _ ha).root)
    have hlen : (insert P U).card ≤ D+1 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ size)
    refine .node _ (U.image (disk L F f)) ws (rep r) (card_image_le.trans size)
      (hl.trans (Nat.mul_le_mul_right _ hlen)) hw (hb P (mem_insert_self _ _))
      (split F f divide) (.inl ?_) ?_
    · intro i hi out
      obtain ⟨Q,hq,hit⟩ := hit F f divide hi out
      exact hb Q (mem_insert_of_mem hq) i hit
    · intro d hd
      obtain ⟨Q,hq,rfl⟩ := mem_image.mp hd
      exact ih Q hq

end
end SAP.Contact.Drawing.Pane
