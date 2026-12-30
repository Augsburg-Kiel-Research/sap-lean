/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.SideCount

@[expose] public section

/-! Every vertical side missing the isolated payments meets only a
constant number of surviving shapes. The bound is independent of the
number of possible addresses or of distinct height scales. -/
namespace SAP.Contact.Drawing
open Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι} {t : Finset (Place P.X)}
    {L : List (Place P.X)} {x : ℚ} {tag : ι ↪ Fin (Fintype.card ι)} {v : Span}
    {iso : Finset (Bands.Segment (Place P.X))}

theorem bar_mem {α : Type} (B : Bands α) (i : α) : Sum.inl i ∈ B.pay i := by
  classical
  exact mem_insert_self ..

theorem Layout.count_large (D : Layout P t L) (hd : 0 < P.d)
    (s : Finset (Place P.X)) (hs : s ⊆ t) (live : ∀ i ∈ s, (Time.body P.X i.val.1).Has x)
    (big : ∀ i ∈ s, i.val.1 ∉ P.small) : (s.card:ℚ) ≤ P.X.capacity/P.d := by
  apply (le_div_iff₀ hd).mpr
  exact count_stack s height bot _ _ hd P.X.cap_pos.le
    (fun i hi => (D.cases _ (hs hi)).resolve_left (big i hi))
    (fun i _ => floor i) (fun i _ => ceiling i)
    (fun i hi j hj => D.spaced (hs hi) (hs hj) (live _ hi) (live _ hj))

theorem Layout.vertical (D : Layout P t L) (hd : 0 < P.d) (safe : Safe (P := P) L tag iso x v)
    (s : Finset (Place P.X)) (hs : s ⊆ t)
    (pay : ∀ i ∈ s, (bands P t).pay i ⊆ iso)
    (touch : ∀ i, ∀ hi : i ∈ s, ∃ y, v.Has y ∧ Shape tag (D.member _ (hs hi)) x y) :
    (s.card:ℚ) ≤ 2 + P.X.capacity/P.d + 2*((4/P.τ^2)/P.τ) := by
  have body (i) (hi : i ∈ s) : ∃ y, v.Has y ∧ At (D.member _ (hs hi)) x y := by
    obtain ⟨y,hy,h⟩ := touch i hi
    have bar : Sum.inl i ∈ iso := pay i hi (bar_mem _ _)
    exact ⟨y,hy,h.resolve_right (fun k => safe _ bar y hy ⟨_,k⟩)⟩
  have live (i) (hi : i ∈ s) : (Time.body P.X i.val.1).Has x := by
    obtain ⟨_,_,h⟩ := body i hi
    exact h.1
  let c := s.filter (fun i => v.Has (center i))
  let u := c.filter (fun i => i.val.1 ∈ P.small)
  let a := u.filter (fun i => upper i = true)
  let b := u.filter (fun i => ¬ upper i = true)
  let e := s.filter (fun i => ¬v.Has (center i))
  let f := c.filter (fun i => i.val.1 ∉ P.small)
  have he : e.card ≤ 2 := vertical_ends (fun i hi j hj => D.legal i (hs hi) j (hs hj))
    (fun i hi => D.member i (hs hi)) body
  have cs : c ⊆ s := filter_subset _ _
  have us : u ⊆ s := (filter_subset _ _).trans cs
  have fs : f ⊆ s := (filter_subset _ _).trans cs
  have hf := D.count_large hd f (fs.trans hs) (fun i hi => live i (fs hi))
    (fun i hi => (mem_filter.mp hi).2)
  have each (z : Bool) (R : Finset (Place P.X)) (hR : R ⊆ u) (side : ∀ i ∈ R, upper i = z) :
      (R.card:ℚ) ≤ (4/P.τ^2)/P.τ :=
    D.count_side safe z R ((hR.trans us).trans hs) (fun i hi => live i (us (hR hi)))
      (fun i hi => (mem_filter.mp (hR hi)).2) side
      (fun i hi => pay i (us (hR hi))) (fun i hi => (mem_filter.mp (mem_filter.mp (hR hi)).1).2)
  have ha := each true a (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
  have hb := each false b (filter_subset _ _) (fun i hi => Bool.eq_false_iff.mpr (mem_filter.mp hi).2)
  have hc : c.card + e.card = s.card := card_filter_add_card_filter_not ..
  have hu : u.card + f.card = c.card := card_filter_add_card_filter_not ..
  have hab : a.card + b.card = u.card := card_filter_add_card_filter_not ..
  rw [← hc,← hu,← hab]
  push_cast
  linarith only [ha,hb,hf,(show (e.card:ℚ) ≤ 2 by exact_mod_cast he)]

end SAP.Contact.Drawing
