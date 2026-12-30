/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadSurvey

@[expose] public section

/-!
# Name uniqueness on a dissection

A reservation in a cell carries two positive inner tests and two
negative outer tests. The negative tests persist on enlarging
the cell, since the positive tests form an interval.
-/
namespace SAP.Quantitative.Trim.Broad
open Finset
variable {ι σ W : Type} (D : Survey σ W) (X : Instance ι) (test : Test ι σ)
    (v l r : ℚ) (a b : σ) (x : W)

structure Ticket (i : ι) (L R : ℚ) : Prop where
  price : v * X.height i ≤ X.profit i
  fit : L + X.height i ≤ R
  low : l ≤ L
  high : R ≤ r
  start : D.passes test a b x i L
  stop : D.passes test a b x i R
  first : ¬test i l a
  last : ¬test i r b

def Booked (S : Stock ι) :=
  ∀ i ∈ S.jobs, Ticket D X test v l r a b x i (S.L i) (S.R i)

variable {D X test v l r a b x} {u L R : ℚ} {c : σ} {y : W} {i : ι} {S T : Stock ι}

theorem Ticket.le (h : Ticket D X test v l r a b x i L R) : L ≤ R :=
  (le_add_of_nonneg_right (X.pos i).le).trans h.fit

theorem Ticket.append (h : Ticket D X test v l u a b x i L R)
    (hx : D.Path l u a b x) (hy : D.Path u r b c y) (hu : u ≤ r)
    (he : Regular D test l r a c) :
    Ticket D X test v l r a c (D.join x y) i L R := by
  have hp := D.glue hx hy
  have hl := h.le.trans h.high
  have hs : D.passes test a c (D.join x y) i L := by
    rw [Survey.passes,D.left hx hy hl]
    exact h.start
  have ht : D.passes test a c (D.join x y) i R := by
    rw [Survey.passes,D.left hx hy h.high]
    exact h.stop
  refine ⟨h.price,h.fit,h.low,h.high.trans hu,hs,ht,h.first,?_⟩
  intro hh
  have hr : D.passes test a c (D.join x y) i r := by
    rw [Survey.passes,(D.last hp).2]; exact hh
  have hm := he _ hp i _ _ _ h.low hl hu le_rfl hs hr
  rw [Survey.passes,D.left hx hy le_rfl,(D.last hx).2] at hm
  exact h.last hm

theorem Ticket.prepend (h : Ticket D X test v u r b c y i L R)
    (hx : D.Path l u a b x) (hy : D.Path u r b c y) (hu : l ≤ u)
    (he : Regular D test l r a c) :
    Ticket D X test v l r a c (D.join x y) i L R := by
  have hp := D.glue hx hy
  have hs : D.passes test a c (D.join x y) i L := by
    rw [Survey.passes,D.right hx hy h.low]
    exact h.start
  have ht : D.passes test a c (D.join x y) i R := by
    rw [Survey.passes,D.right hx hy (h.low.trans h.le)]
    exact h.stop
  refine ⟨h.price,h.fit,hu.trans h.low,h.high,hs,ht,?_,h.last⟩
  intro hh
  have hl : D.passes test a c (D.join x y) i l := by
    rw [Survey.passes,(D.first hp).2]; exact hh
  have hm := he _ hp i _ _ _ le_rfl hu h.low (h.le.trans h.high) hl hs
  rw [Survey.passes,D.right hx hy le_rfl,(D.first hy).2] at hm
  exact h.first hm

theorem Booked.disjoint (h : Booked D X test v l u a b x S)
    (g : Booked D X test v u r b c y T)
    (hx : D.Path l u a b x) (hy : D.Path u r b c y)
    (he : Regular D test l r a c) : Disjoint S.jobs T.jobs := by
  refine disjoint_left.mpr fun i hi hj => ?_
  have h₁ := h _ hi
  have h₂ := g _ hj
  have hl := h₁.le.trans h₁.high
  have hs : D.passes test a c (D.join x y) i (S.L i) := by
    rw [Survey.passes,D.left hx hy hl]
    exact h₁.start
  have ht : D.passes test a c (D.join x y) i (T.L i) := by
    rw [Survey.passes,D.right hx hy h₂.low]
    exact h₂.start
  have hm := he _ (D.glue hx hy) i _ _ _ h₁.low hl h₂.low (h₂.le.trans h₂.high) hs ht
  rw [Survey.passes,D.left hx hy le_rfl,(D.last hx).2] at hm
  exact h₁.last hm

variable [LinearOrder ι]
theorem Booked.join (h : Booked D X test v l r a b x S)
    (g : Booked D X test v l r a b x T) : Booked D X test v l r a b x (S.join T) := by
  intro i hi
  by_cases hh : i ∈ S.jobs
  · simpa only [Stock.join,ite_eq_left hh] using h _ hh
  · simpa only [Stock.join,ite_eq_right hh] using g _ ((mem_union.mp hi).resolve_left hh)

theorem Booked.append (h : Booked D X test v l u a b x S)
    (g : Booked D X test v u r b c y T)
    (hx : D.Path l u a b x) (hy : D.Path u r b c y) (hl : l ≤ u) (hr : u ≤ r)
    (he : Regular D test l r a c) :
    Booked D X test v l r a c (D.join x y) (S.join T) :=
  Booked.join (fun i hi => (h i hi).append hx hy hr he)
    (fun i hi => (g i hi).prepend hx hy hl he)

end SAP.Quantitative.Trim.Broad
