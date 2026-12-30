/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterCut

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι}
    {s : Bool → Finset (Place P.X)} {L : List (Place P.X)} {far : Bool}
    {p q i j : Place P.X} {x y : ℚ} (D : Rules P s L far)

open scoped Classical
variable {J : Finset (Item P.X)} {tag : ι ↪ Fin (Fintype.card ι)} {w : Wall}
    (safe : Pane.wallSafe (win (label L tag far) ordinate) J w)

include D safe

theorem Rules.side_extra (u : Finset (Place P.X)) (hu : u ⊆ s true)
    (pay' : ∀ i ∈ u, pay (book P s far) (i,true) ⊆ J)
    (ht : ∀ i ∈ u, Pane.hits (pool L far) (label L tag far) w (i,true)) :
    u.card ≤ limit := by
  have act (p) (hp : p ∈ u) := D.hit safe (hu hp) (pay' _ hp) (ht p hp)
  by_cases hf : far = true
  · cases w with
    | vertical x v =>
      apply D.vertical hf (safe_vertical (P := P) (s := s) safe) u hu
        (fun i hi => section_pay (P := P) (s := s) (a := true) (p := i) (far := far) (hu hi) (pay' _ hi))
      intro p hp
      obtain ⟨_,z,⟨hv,rfl⟩,h⟩ := act p hp
      exact ⟨z,hv,h⟩
    | horizontal y v =>
      apply le_trans _ (Nat.le_add_left 2 ⌈ratio⌉₊)
      apply endpoints (fun p hp q hq h => D.ok (hu hp) (hu hq) (by simpa using h))
        (fun p hp => D.mem (hu hp)) v.lo y v.hi y
      intro p hp
      obtain ⟨x,_,⟨hv,rfl⟩,h⟩ := act p hp
      by_cases hl : (Time.body P.X p.val.1).Has v.lo
      · exact .inl ⟨hl,h.2⟩
      by_cases hr : (Time.body P.X p.val.1).Has v.hi
      · exact .inr ⟨hr,h.2⟩
      obtain ⟨l,r⟩ := Span.endpoint_or_contains hv h.1 hl hr
      have pt := private_slot tag (D.clock _ (D.mem (hu hp)))
      apply False.elim
      apply safe _ (pay' _ hp (self _ _)) (time tag p) y
        ⟨⟨l.le.trans pt.1,pt.2.trans r.le⟩,rfl⟩
      change (label L tag far (p,true)).post.on _ _
      rw [D.label_post tag (hu hp)]
      simp only [post,hf,ite_true]
      exact ⟨single.mpr rfl,extended_sub _ _ _ h.2⟩
  · have he : u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨x,y,hw,ha⟩ := act p hp
      apply safe _ (pay' _ hp (self _ _)) x y hw
      change (label L tag far (p,true)).post.on _ _
      rw [D.label_post tag (hu hp)]
      simp only [post,ite_true,ite_eq_right hf]
      exact ha
    simp [he]

end SAP.Outer
