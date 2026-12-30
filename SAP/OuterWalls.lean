/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterWidth

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι}
    {s : Bool → Finset (Place P.X)} {L : List (Place P.X)} {far : Bool}
    {p q i j : Place P.X} {x y : ℚ} (D : Rules P s L far)

open scoped Classical
variable {J : Finset (Item P.X)} {tag : ι ↪ Fin (Fintype.card ι)}

include D
theorem Rules.side (hd : 0 < P.d) (w : Wall)
    (safe : Pane.wallSafe (win (label L tag far) ordinate) J w)
    (u : Finset (Copy P.X)) (hu : u ⊆ Payments.keep (both s) (pay (book P s far)) J)
    (ht : ∀ i ∈ u, Pane.hits (pool L far) (label L tag far) w i) :
    u.card ≤ rate P.X.capacity P.d P.τ + limit := by
  let f (a : Bool) := (s a).filter fun p => (p,a) ∈ u
  have sub (a : Bool) : f a ⊆ s a := filter_subset _ _
  have charges (a : Bool) (p) (hp : p ∈ f a) :
      pay (book P s far) (p,a) ⊆ J := (mem_filter.mp (hu (mem_filter.mp hp).2)).2
  have touch (a : Bool) (p) (hp : p ∈ f a) := ht (p,a) (mem_filter.mp hp).2
  have h₁ := D.side_old safe hd _ (sub false) (charges false) (touch false)
  have h₂ := D.side_extra safe _ (sub true) (charges true) (touch true)
  have hs : u ⊆ both f := by
    rintro ⟨p,a⟩ h
    exact (mem_both _ _ _).mpr (mem_filter.mpr
      ⟨(mem_both _ _ _).mp (mem_filter.mp (hu h)).1,h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans h₁) (card_image_le.trans h₂)))

theorem Rules.walls (hd : 0 < P.d) (ws : List Wall)
    (hw : ∀ w ∈ ws, Pane.wallSafe (win (label L tag far) ordinate) J w)
    (u : Finset (Copy P.X)) (hu : u ⊆ Payments.keep (both s) (pay (book P s far)) J)
    (touch : ∀ p ∈ u, ∃ w ∈ ws, Pane.hits (pool L far) (label L tag far) w p) :
    u.card ≤ ws.length * (rate P.X.capacity P.d P.τ + limit) := by
  induction ws generalizing u with
  | nil =>
    have : u = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by simpa using touch p hp
    simp [this]
  | cons w ws ih =>
    let f := Pane.hits (pool L far) (label L tag far) w
    have H := D.side hd w (hw w List.mem_cons_self) (u.filter f) ((filter_subset _ _).trans hu)
      (fun p hp => (mem_filter.mp hp).2)
    have T : (u.filter fun p => ¬f p).card ≤ ws.length * (rate P.X.capacity P.d P.τ + limit) := by
      apply ih (fun v hv => hw v (List.mem_cons_of_mem _ hv)) _ ((filter_subset _ _).trans hu)
      intro p hp
      obtain ⟨v,hv,ht⟩ := touch p (mem_filter.mp hp).1
      refine ⟨v,(List.mem_cons.mp hv).resolve_left ?_,ht⟩
      rintro rfl
      exact (mem_filter.mp hp).2 ht
    rw [List.length_cons,Nat.succ_mul,←card_filter_add_card_filter_not f,add_comm]
    exact Nat.add_le_add T H

end SAP.Outer
