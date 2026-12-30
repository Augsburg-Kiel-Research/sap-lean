/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterCount

@[expose] public section

/-! Transfer from the shared dissection to either of its two systems of
payment segments. -/
namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι}
    {s : Bool → Finset (Place P.X)} {L : List (Place P.X)} {far : Bool}
    {p q i j : Place P.X} {x y : ℚ} (D : Rules P s L far)

open scoped Classical
noncomputable section

variable (P s far) (J : Finset (Item P.X)) (a : Bool)

def sectionAt := ((book P s far a).collection (s a)).filter fun e => (e,a) ∈ J

variable {P s far J a} {tag : ι ↪ Fin (Fintype.card ι)} {w : Wall}
    (safe : Pane.wallSafe (win (label L tag far) ordinate) J w)

theorem section_pay (hp : p ∈ s a) (h : pay (book P s far) (p,a) ⊆ J) :
    (book P s far a).pay p ⊆ sectionAt P s far J a := by
  intro e he
  exact mem_filter.mpr ⟨in_collection.mpr ⟨p,hp,he⟩,h (mem_image.mpr ⟨e,he,rfl⟩)⟩

include D safe

theorem Rules.hit (hp : p ∈ s a) (h : pay (book P s far) (p,a) ⊆ J)
    (ht : Pane.hits (pool L far) (label L tag far) w (p,a)) :
    ∃ x y, w.on x y ∧ At (D.mem hp) x y := by
  obtain ⟨_,x,y,hw,ha⟩ := ht
  have he := ha.resolve_right (safe _ (h (self _ _)) x y hw)
  rw [D.label_body tag hp] at he
  exact ⟨x,y,hw,he⟩

theorem Rules.safe_old : wallSafe L tag (sectionAt P s far J false) w := by
  intro e he x y hw hn
  obtain ⟨h,hj⟩ := mem_filter.mp he
  apply safe _ hj _ _ hw
  cases e with
  | inl p =>
    have hp : p ∈ s false := (book P s far false).paid_bar h
    obtain ⟨_,hx,hy⟩ := hn
    rw [win,D.label_post tag hp]
    exact ⟨single.mpr hx.symm,hy.1,hy.2.trans (le_max_right _ _)⟩
  | inr i =>
    obtain ⟨p,T⟩ := i
    exact (on_fragment s (book P s far) _ _ ((mem_paid _ _ _ _).mpr h)).mpr
      ⟨hn.1,hn.2.symm⟩

theorem Rules.side_old (hd : 0 < P.d)
    (u : Finset (Place P.X)) (hu : u ⊆ s false)
    (pay' : ∀ i ∈ u, pay (book P s far) (i,false) ⊆ J)
    (ht : ∀ i ∈ u, Pane.hits (pool L far) (label L tag far) w (i,false)) :
    u.card ≤ rate P.X.capacity P.d P.τ := by
  have hpay (i) (hi : i ∈ u) :
      (bands P (s false)).pay i ⊆ sectionAt P s far J false :=
    section_pay (P := P) (s := s) (a := false) (p := i) (far := far) (hu hi) (pay' i hi)
  apply D.old.side_bound hd hu hpay w (D.safe_old safe)
  intro i hi
  obtain ⟨x,y,hw,ha⟩ := D.hit safe (hu hi) (pay' _ hi) (ht i hi)
  exact ⟨D.mem (hu hi),x,y,hw,.inl ha⟩

omit D safe in
theorem safe_vertical {v : Span}
    (h : Pane.wallSafe (win (label L tag far) ordinate) J (.vertical x v)) :
    (system (s true) far).avoids (sectionAt P s far J true) false x v := by
  intro i T he _ hx hy
  obtain ⟨hb,hj⟩ := mem_filter.mp he
  exact h _ hj x (line i) ⟨hy,rfl⟩
    ((on_fragment s (book P s far) _ _ ((mem_paid _ _ _ _).mpr hb)).mpr ⟨hx,rfl⟩)

end
end SAP.Outer
