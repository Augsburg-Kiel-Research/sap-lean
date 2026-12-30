/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterCross

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι}
    {s : Bool → Finset (Place P.X)} {L : List (Place P.X)} {far : Bool}
    {p q i j : Place P.X} {x y : ℚ} (D : Rules P s L far)

variable (tag : ι ↪ Fin (Fintype.card ι)) {a b : Bool}

include D

theorem Rules.unique_center (hp : (book P s far a).busy p x)
    (hq : (book P s far b).busy q x) (he : ordinate a p = ordinate b q) :
    (p,a) = (q,b) := by
  cases a <;> cases b
  · have hl := (mem_filter.mp (Classical.choose_spec hp.2).1.1).1
    have hr := (mem_filter.mp (Classical.choose_spec hq.2).1.1).1
    exact D.centers (x := x) hl hr hp.1 hq.1 he
  · obtain ⟨hf,hu,hx,_⟩ := D.high_busy (p := q) hq
    have h := (Classical.choose_spec hp.2).1.1
    have hm := (Time.meet P.X p.val.1 q.val.1).mp ⟨_,hp.1,hx⟩
    exact ((D.two_regions hf h hu hm).1 he).elim
  · obtain ⟨hf,hu,hx,_⟩ := D.high_busy (p := p) hp
    have h := (Classical.choose_spec hq.2).1.1
    have hm := (Time.meet P.X q.val.1 p.val.1).mp ⟨_,hq.1,hx⟩
    exact ((D.two_regions hf h hu hm).1 he.symm).elim
  · obtain ⟨hf,hl,hx,_⟩ := D.high_busy (p := p) hp
    obtain ⟨_,hr,hy,_⟩ := D.high_busy (p := q) hq
    exact D.centers hl hr hx hy (D.lines hf hl hr he)

theorem Rules.unique (e : Item P.X) (he : e ∈ paid s (book P s far))
    (d : Item P.X) (hd : d ∈ paid s (book P s far)) (x y : ℚ)
    (u : (win (label L tag far) ordinate e).on x y)
    (v : (win (label L tag far) ordinate d).on x y) : e = d := by
  let B := book P s far
  let F := label L tag far
  have bar {p : Place P.X} {a : Bool} (h : (.inl p,a) ∈ paid s B) : p ∈ s a :=
    (B a).paid_bar ((mem_paid s B _ _).mp h)
  have hor {T : Set ℚ} {p : Place P.X} {a : Bool} (h : (.inr (p,T),a) ∈ paid s B)
      (z : (win F ordinate (.inr (p,T),a)).on x y) :
      x ∈ T ∧ (B a).busy p x ∧ ordinate a p = y := by
    obtain ⟨hx,hy⟩ := (on_fragment s B F ordinate h).mp z
    exact ⟨hx,(B a).paid_busy ((mem_paid s B _ _).mp h) hx,hy⟩
  rcases e with ⟨p|⟨p,T⟩,a⟩ <;> rcases d with ⟨q|⟨q,U⟩,b⟩
  · exact congrArg key (D.unique_bar tag (bar he) (bar hd) u v)
  · obtain ⟨_,h,rfl⟩ := hor hd v
    exact (D.bar_free tag (bar he) h u).elim
  · obtain ⟨_,h,rfl⟩ := hor he u
    exact (D.bar_free tag (bar hd) h v).elim
  · obtain ⟨hx,h,h'⟩ := hor he u
    obtain ⟨hy,k,k'⟩ := hor hd v
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (D.unique_center h k (h'.trans k'.symm))
    rw [overlap s B he hd hx hy]

end SAP.Outer
