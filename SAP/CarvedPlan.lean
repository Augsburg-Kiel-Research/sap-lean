/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Carved

@[expose] public section

namespace SAP.Contact.Drawing
open Dissection Finset
noncomputable section
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    {L : List (Place X)} {tag : ι ↪ Fin (Fintype.card ι)} {F J : Finset (Items X)}
    (I : Ink L tag F) (f : Axis) {k B D cap : ℕ} {P : Set Point}

theorem Ink.plan (hc : Clocks L) (sub : J ⊆ F) (tree : Carved (I.region f) J k B D P) :
    Plan L tag (menu L tag k ((D+1)*B) cap D) J ((D+1)*B) (disk L tag f P) := by
  have rep {Q} (r : Outline Q k B) :
      disk L tag f Q ∈ (menu L tag k ((D+1)*B) cap D).disks := by
    obtain ⟨bs,ws,hb,hw,eq,hi⟩ := r.traced tag f hc
    exact present _ _ ⟨bs,ws,hb,hw.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),eq,hi⟩
  induction tree with
  | leaf P r safe one =>
    obtain ⟨ws,hl,hw,hb⟩ := I.gather f sub {P} (k := k) (B := B) (by
      intro A ha; rw [mem_singleton.mp ha]; exact ⟨⟨r⟩,safe⟩)
    refine .node _ ∅ ws (rep r) (by simp) (hl.trans (Nat.mul_le_mul_right _ (by simp)))
      hw (hb P (mem_singleton_self P)) ?_ (.inr ?_) (by simp)
    · constructor <;> simp
    · intro i hi j hj hi' hj'
      exact Sum.inl.inj (one _ hi' _ hj'
        ((I.bar_sub f (sub hi')).trans ((inside_iff tag f).mp hi).2)
        ((I.bar_sub f (sub hj')).trans ((inside_iff tag f).mp hj).2))
  | step P U r safe size divide children ih =>
    obtain ⟨ws,hl,hw,hb⟩ := I.gather f sub (insert P U) (k := k) (B := B) (by
      intro A ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨⟨r⟩,safe⟩
      · exact (children _ ha).root)
    have hlen : (insert P U).card ≤ D+1 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ size)
    refine .node _ (U.image (disk L tag f)) ws (rep r) (card_image_le.trans size)
      (hl.trans (Nat.mul_le_mul_right _ hlen)) hw (hb P (mem_insert_self _ _))
      (divide.split tag f hc) (.inl ?_) ?_
    · intro i hi out
      obtain ⟨Q,hq,hit⟩ := divide.hit tag f hc hi out
      exact hb Q (mem_insert_of_mem hq) i hit
    · intro d hd
      obtain ⟨Q,hq,rfl⟩ := mem_image.mp hd
      exact ih Q hq

/-- Uniform real dissection statement. The finite family of extra
windows only prescribes the size of the enclosing frame. -/
def Dissections (k B D : ℕ) (δ : ℚ) : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset α) (win : α → Window) (w : α → ℚ), (∀ e ∈ F, 0 ≤ w e) →
    (∀ e ∈ F, ∀ d ∈ F, ∀ x y, (win e).on x y → (win d).on x y → e = d) →
    ∀ A : Finset ℚ, ∃ (f : Axis) (P : Set Point) (J : Finset α), J ⊆ F ∧
      (F \ J).sum w ≤ δ*F.sum w ∧
      (∀ a : Window, a.ends ⊆ A → (f.cell a).box ⊆ interior P) ∧
      Carved (fun e => (f.cell (win e)).box) J k B D P

theorem partitionable (hc : Clocks L) {δ : ℚ} (h : Dissections k B D δ) :
    Partitionable L tag (menu L tag k ((D+1)*B) cap D) (frame L) ((D+1)*B) δ := by
  intro F seg w hw
  obtain ⟨I⟩ := ink seg
  obtain ⟨f,P,J,hJ,loss,outer,t⟩ := h _ F I.win w hw
    (fun e he d hd x y a b => I.unique _ he _ hd x y ((I.on _ he _ _).mpr a)
      ((I.on _ hd _ _).mpr b)) (coords L tag)
  have he : disk L tag f P = frame L := by
    apply at_frame
    intro i hi
    exact Set.union_subset (outer _ (seen tag hi).1) (outer _ (seen tag hi).2.1)
  exact ⟨J,loss,he ▸ I.plan f hc hJ t⟩

end
end SAP.Contact.Drawing
