/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PanePlan

@[expose] public section

/-! A geometric drawing with bounded total charges gives a
profit comparison for the ordinary dissection table. -/
namespace SAP.Contact.Drawing.Pane
open Dissection Finset
noncomputable section
open scoped Classical

variable {α : Type} [DecidableEq α] {β : Type}
    {L : List α} {F : α → Pane} {win : β → Window} {J : Finset β}
    {key : α → β} {M : Menu α} {B : ℕ} {p : Disk α}

theorem Plan.tree {ok : α → α → Prop} [DecidableRel ok] {s : Finset α}
    (member : ∀ i ∈ s, i ∈ L)
    (isolated : ∀ i ∈ s, key i ∈ J)
    (sep : ∀ {i j}, i ∈ L → j ∈ L → Separate F i j → ok i j)
    (size : 1 ≤ M.cap)
    (walls : ∀ ws : List Wall, ws.length ≤ B → (∀ w ∈ ws, wallSafe win J w) →
      ∀ u ⊆ s, (∀ i ∈ u, ∃ w ∈ ws, hits L F w i) → u.card ≤ M.cap)
    (plan : Plan L F win J key M B p) : M.Tree ok s p := by
  induction plan with
  | node p ps ws disk degree complexity safe boundary step cut children ih =>
    have bound := walls ws complexity safe
    refine Menu.Tree.node p ps disk degree ?_ ?_ step.inside ?_ ?_ ih
    · exact bound _ inter_subset_left (fun i hi => boundary i (mem_inter.mp hi).2)
    · let u := Menu.pending s p ps
      have sub (i) (hi : i ∈ u) := mem_inter.mp (mem_sdiff.mp hi).1
      rcases cut with step|leaf
      · exact bound u (fun i hi => (sub i hi).1)
          (fun i hi => step i (sub i hi).2 (mem_sdiff.mp hi).2)
      · have hu : u.card ≤ 1 := card_le_one.mpr (fun i hi j hj =>
          leaf i (sub i hi).2 j (sub j hj).2
            (isolated i (sub i hi).1) (isolated j (sub j hj).1))
        exact hu.trans size
    · intro b hb i hi j hj hn ht
      exact sep (member j hj) (step.full _ hb i hi)
        (step.outside b hb i hi j (member j hj) hn ht)
    · intro b hb c hc' ne i hi j hj
      obtain ⟨h,h'⟩ := step.apart b hb c hc' ne i hi j hj
      exact ⟨h,sep (step.full _ hb i hi) (step.full _ hc' j hj) h'⟩

open Payments

variable [DecidableEq β] {ι : Type} [DecidableEq ι] {X : Instance ι}
    (c : Candidates X α) (L : List α) (F : α → Pane) (win : β → Window)
    (key : α → β) (pay : α → Finset β) (s : Finset α)

theorem recover_budget {k b d cap : ℕ} {γ δ : ℚ}
    (dis : Dissections k b d (γ/4))
    (legal : Legal c.ok s) (ids : ∀ i ∈ s, i ∈ L)
    (sep : ∀ {i j}, i ∈ L → j ∈ L → Separate F i j → c.ok i j)
    (inj : Function.Injective key)
    (post : ∀ i, key i ∈ segments s pay → win (key i) = (F i).post)
    (self : ∀ i ∈ s, key i ∈ pay i)
    (allow : γ/4 * (segments s pay).sum (cost s c.weight pay) ≤ δ*s.sum c.weight)
    (unique : ∀ e ∈ segments s pay, ∀ e' ∈ segments s pay, ∀ x y,
      (win e).on x y → (win e').on x y → e = e')
    (size : 1 ≤ cap)
    (walls : ∀ J ⊆ segments s pay, ∀ ws : List Wall,
      ws.length ≤ (d+1)*b → (∀ w ∈ ws, wallSafe win J w) →
      ∀ u ⊆ keep s pay J, (∀ i ∈ u, ∃ w ∈ ws, hits L F w i) → u.card ≤ cap) :
    (1-δ)*s.sum c.weight ≤ X.value ((menu L F k ((d+1)*b) cap d).solve c (frame L)).tasks := by
  let w := cost s c.weight pay
  have hw (e) (_ : e ∈ segments s pay) : 0 ≤ w e := sum_nonneg fun i _ =>
    ite_nonneg (X.profit_nonneg _) le_rfl
  obtain ⟨f,P,J,hJ,loss,outer,t⟩ := dis β (segments s pay) win w hw unique (coords L F)
  have he : disk L F f P = frame L := by
    apply at_frame
    intro i hi
    exact Set.union_subset (outer _ (seen F hi).1) (outer _ (seen F hi).2.1)
  have pl := plan L F win J key (cap := cap) f inj (fun i hi => post _ (hJ hi)) t
  rw [he] at pl
  have sub : keep s pay J ⊆ s := filter_subset _ _
  have bound := (Payments.loss s c.weight pay J (fun i _ => X.profit_nonneg _)).trans
    (loss.trans allow)
  apply le_trans (b := (keep s pay J).sum c.weight) (by linarith only [bound])
  have member : ∀ i ∈ keep s pay J, i ∈ L := fun i hi => ids i (sub hi)
  have isolated : ∀ i ∈ keep s pay J, key i ∈ J :=
    fun i hi => (mem_filter.mp hi).2 (self i (sub hi))
  exact Menu.recover _ c _ (fun i hi j hj => legal i (sub hi) j (sub hj))
    member (fun i hi => List.mem_toFinset.mpr (member i hi))
    (pl.tree member isolated sep size (walls J hJ))

theorem recover {k b d cap : ℕ} {γ : ℚ} (hg : 0 ≤ γ)
    (dis : Dissections k b d (γ/4))
    (legal : Legal c.ok s) (ids : ∀ i ∈ s, i ∈ L)
    (sep : ∀ {i j}, i ∈ L → j ∈ L → Separate F i j → c.ok i j)
    (inj : Function.Injective key)
    (post : ∀ i, key i ∈ segments s pay → win (key i) = (F i).post)
    (self : ∀ i ∈ s, key i ∈ pay i)
    (few : ∀ i ∈ s, (pay i).card ≤ 4)
    (unique : ∀ e ∈ segments s pay, ∀ e' ∈ segments s pay, ∀ x y,
      (win e).on x y → (win e').on x y → e = e')
    (size : 1 ≤ cap)
    (walls : ∀ J ⊆ segments s pay, ∀ ws : List Wall,
      ws.length ≤ (d+1)*b → (∀ w ∈ ws, wallSafe win J w) →
      ∀ u ⊆ keep s pay J, (∀ i ∈ u, ∃ w ∈ ws, hits L F w i) → u.card ≤ cap) :
    (1-γ)*s.sum c.weight ≤ X.value ((menu L F k ((d+1)*b) cap d).solve c (frame L)).tasks := by
  refine recover_budget c L F win key pay s dis legal ids sep inj post self ?_ unique size walls
  have h := mul_le_mul_of_nonneg_left (budget s c.weight pay (fun i _ => X.profit_nonneg _) few)
    (show 0 ≤ γ/4 by positivity)
  linarith only [h]

end
end SAP.Contact.Drawing.Pane
