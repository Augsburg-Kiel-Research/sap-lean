/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionPath

@[expose] public section

/-! A bundle is specified by its two end cells in inward coordinates.
All intervening cells are reserved. Opposite-edge auxiliary cells never
conflict with such a reservation. -/
namespace SAP.Position
open Finset
open Tiny (inward inward_fits)
open Quantitative.Cutoff (shortCutoff)

abbrev Span := grid.Cell × grid.Cell

def hit (A : Plan) (b : Span) (p : Place) :=
  p.1 = A.edge ∧ grid.left b.1 < grid.right p.2 ∧ grid.left p.2 < grid.right b.2

instance hitDec (A : Plan) (b : Span) (p : Place) : Decidable (hit A b p) := by
  unfold hit; infer_instance

variable {ι : Type} {P : Classes ι} {z : ι → Choice} {side : ι → Bool} {y : ι → ℝ}
    {i j : ι} {A : Plan} {u v : Span} {p : Place}

structure Visible (A : Plan) (P : Classes ι) (y : ι → ℝ) (side : ι → Bool) (i : ι) : Prop where
  neighbor : i ∈ P.J
  edge : side i = A.edge
  height : shortCutoff*P.room i ≤ P.X.height i
  scale : ∃ q ∈ A.scales, (A.α:ℝ)*q ≤ inward P.X y A.edge i ∧
    inward P.X y A.edge i + P.X.height i ≤ 2*q

structure Booked (A : Plan) (P : Classes ι) (y : ι → ℝ) (i : ι) (u : Span) : Prop where
  neighbor : i ∈ P.J
  enclosure : Encloses A (P.room i) (P.X.height i) (inward P.X y A.edge i) u.1 u.2

theorem Visible.book (hv : Visible A P y side i) (hy : P.X.Fits P.s y)
    (hs : Sides P y side) : ∃ u, Booked A P y i u := by
  have hn := (mem_filter.mp hv.neighbor).1
  have hr := (P.X.pos i).trans_le (Classes.room_bounds hy hn).1
  obtain ⟨q,hq,hl,hu⟩ := hv.scale
  have hh := hs.range i hn
  rw [hv.edge] at hh
  obtain ⟨c,d,h⟩ := enclose A hr hv.height hq hl hu hh
  exact ⟨(c,d),hv.neighbor,h⟩

theorem inside (h : hit A u p) :
    grid.left u.1 ≤ grid.left p.2 ∧ grid.right p.2 ≤ grid.right u.2 := by
  constructor
  · rcases eq_or_ne u.1 p.2 with he|he
    · exact he ▸ le_rfl
    · exact (Ramp.ordered u.1).le.trans ((grid.apart _ _ he).resolve_right h.2.1.not_ge)
  · rcases eq_or_ne u.2 p.2 with he|he
    · exact he ▸ le_rfl
    · exact ((grid.apart _ _ he).resolve_left h.2.2.not_ge).trans (Ramp.ordered u.2).le

theorem Booked.input (h : Booked A P y i u) : i ∈ P.s :=
  sub_near P (mem_filter.mp h.neighbor).1

theorem Booked.ends (h : Booked A P y i u) :
    hit A u (A.edge,u.1) ∧ hit A u (A.edge,u.2) := by
  have hh := lt_of_lt_of_le (P.X.pos i) h.enclosure.fit
  have he := A.mono.lt_iff_lt.mp (sub_pos.mp hh)
  exact ⟨⟨rfl,Ramp.ordered _,he⟩,⟨rfl,he,Ramp.ordered _⟩⟩

theorem Booked.path (h : Booked A P y i u) (hy : P.X.Fits P.s y)
    (hz : Divided P z y) (hs : Sides P y side) (he : side i = A.edge)
    (hp : hit A u p) : FitsPath P z i p := by
  have hn := (mem_filter.mp h.neighbor).1
  have h₀ := (inward_fits hy A.edge).bottom i h.input
  have h₁ := hs.range i hn
  rw [he] at h₁
  have h₂ := (Rat.cast_le (K := ℝ) |>.mpr (inside hp).2).trans h.enclosure.upper
  have h₃ := add_nonneg h₀ (P.X.height_pos i).le
  have h₄ := Rat.cast_pos (K := ℝ) |>.mpr grid.pos
  refine ⟨⟨h.enclosure.first.1.trans (le_of_not_gt fun he =>
    hp.2.1.not_ge (grid.order _ _ (.inl he))),
    (le_of_not_gt fun he => hp.2.2.not_ge (grid.order _ _ (.inl he))).trans
      h.enclosure.last.2⟩,?_,?_⟩
  · apply le_trans _ (Classes.room_bounds hy hn).2
    exact Rat.cast_le.mp (h₂.trans ((mul_le_of_le_one_left h₃ (by linarith)).trans h₁))
  · intro j hj
    have hc := hs.access i hn j hj
    rw [he] at hc
    rw [hp.1]
    have hl := mul_le_mul_of_nonneg_left hc shrink
    exact Rat.cast_le.mp (h₂.trans (hl.trans
      ((mul_le_mul_of_nonneg_right (by linarith) (h₃.trans hc)).trans
        (hz.floor A.edge j (mem_filter.mp hj).1))))

theorem Booked.below (h : Booked A P y i u) (hy : P.X.Fits P.s y) :
    (grid.right u.2:ℝ) ≤ inward P.X y A.edge i + P.X.height i :=
  h.enclosure.upper.trans (mul_le_of_le_one_left
    (add_nonneg ((inward_fits hy A.edge).bottom _ h.input) (P.X.height_pos i).le)
    (by linarith [(Rat.cast_pos (K := ℝ) |>.mpr grid.pos)]))

theorem Booked.separate (h : Booked A P y i u) (h' : Booked A P y j v)
    (hy : P.X.Fits P.s y) (hne : i ≠ j) (hm : P.X.Meet i j)
    (hp : hit A u p) : ¬hit A v p := by
  intro hq
  rcases (inward_fits hy A.edge).sep i h.input j h'.input hne hm with hl|hl
  · exact hq.2.1.not_ge ((inside hp).2.trans
      (Rat.cast_le.mp ((h.below hy).trans (hl.trans h'.enclosure.lower))))
  · exact hp.2.1.not_ge ((inside hq).2.trans
      (Rat.cast_le.mp ((h'.below hy).trans (hl.trans h.enclosure.lower))))

theorem Booked.clear (h : Booked A P y i u) (hy : P.X.Fits P.s y)
    (hj : j ∈ P.S) (hu : Uses A P.X y P.room side j p)
    (hm : P.X.Meet j i) : ¬hit A u p := by
  intro hp
  have hr : p.2.2.val ≠ grid.n := fun he => (hu.reserve he).1 hp.1
  have he := (hu.regular hr).trans hp.1
  have hn : j ≠ i := fun e => (mem_filter.mp hj).2
    (e.symm ▸ (mem_filter.mp h.neighbor).2)
  obtain ⟨hd,hb⟩ := hu.located.displacement hr
  rw [he] at hd hb
  rcases (inward_fits hy A.edge).sep j (sub_near P (mem_filter.mp hj).1) i h.input hn hm
    with hl|hl
  · exact hp.2.1.not_ge (Rat.cast_le.mp (hb.trans ((le_add_of_nonneg_right
      (P.X.height_pos j).le).trans (hl.trans h.enclosure.lower))))
  · exact hp.2.2.not_ge (Rat.cast_le.mp (h.enclosure.upper.trans
      ((mul_le_mul_of_nonneg_left hl shrink).trans hd)))

end SAP.Position
