/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointClock

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

variable {R : Pins P y D a B} {U l u : Finset ι} {d : Bool} {w : ι → Bool}
    (h : Visible R U d w)

open Contact (large Place Listing flip reflect candidates)
open Contact.Drawing (bot top height center)
open Dissection
variable {L : List (Place P.X)} {t : Finset (Place P.X)} {p q : Place P.X}

structure Listed (R : Pins P y D a B) (U : Finset ι) (d : Bool) (w : ι → Bool)
    (l u : Finset ι) (ans : Answer ι) : Prop where
  geom : Outer.Geometry P y
  vis : Visible R U d w
  lo : l ⊆ lower P y D a U
  up : u ⊆ edge P y D (!a)
  low : ∀ i ∈ l, (ans.addr i:ℝ) ≤ inward P.X y a i
  high : ∀ i ∈ u, (flip P.X ans.addr i:ℝ) ≤ inward P.X y (!a) i
  hold : ∀ i ∈ l, i ∈ P.S → P.X.height (R.floor i) ≤ ans.addr i
  order : ∀ i ∈ l, ∀ j ∈ l, P.X.Meet i j →
    inward P.X y a i + P.X.height i ≤ inward P.X y a j →
    ans.addr i+P.X.height i ≤ ans.addr j

structure Drawing (R : Pins P y D a B) (U : Finset ι) (d : Bool) (w : ι → Bool)
    (t : Finset (Place P.X)) (L : List (Place P.X)) : Prop where
  geom : Outer.Geometry P y
  vis : Visible R U d w
  legal : Legal (Contact.data P.X).ok t
  clock : Contact.Drawing.Clocks L
  member : ∀ p ∈ t, p ∈ L
  slot : ∀ p ∈ t, Watch R p.val.1 p.val.2.2
  task : ∀ p ∈ t, p.val.1 ∈ lower P y D a U ∨ p.val.1 ∈ edge P y D (!a) ∨ P.d ≤ height p
  low : ∀ p ∈ t, p.val.1 ∈ lower P y D a U → (bot p:ℝ) ≤ inward P.X y a p.val.1
  high : ∀ p ∈ t, p.val.1 ∈ edge P y D (!a) →
    (P.X.capacity:ℝ) - top p ≤ inward P.X y (!a) p.val.1
  hold : ∀ p ∈ t, p.val.1 ∈ P.S → P.X.height (R.floor p.val.1) ≤ bot p
  order : ∀ p ∈ t, ∀ q ∈ t, p.val.1 ∈ P.S → q.val.1 ∈ P.S → P.X.Meet p.val.1 q.val.1 →
    inward P.X y a p.val.1 + height p ≤ inward P.X y a q.val.1 → top p ≤ bot q

theorem low_spec (h : Visible R U d w) (hi : i ∈ lower P y D a U) : i ∈ P.near ∧ D i = a := by
  rcases mem_union.mp hi with he|hu
  · exact ⟨(mem_filter.mp (explicit he)).1,(mem_filter.mp he).2⟩
  · have hs := mem_T (Pins.sub (h.sub hu))
    exact ⟨(mem_filter.mp hs.1).1,hs.2.1⟩

theorem upper_spec (hi : i ∈ edge P y D a) : i ∈ P.near ∧ D i = a :=
  ⟨(mem_filter.mp (explicit hi)).1,(mem_filter.mp hi).2⟩

theorem split (h : Visible R U d w) : Disjoint (lower P y D a U) (edge P y D (!a)) := by
  refine disjoint_left.mpr fun i hi hu => ?_
  have e := (low_spec h hi).2.symm.trans (upper_spec hu).2
  cases a <;> contradiction

omit [DecidableEq ι] in
theorem small_excludes (hi : i ∈ P.near) : ¬P.d ≤ P.X.height i :=
  (mem_filter.mp (mem_filter.mp hi).1).2

variable {ans : Answer ι} (F : Listed R U d w l u ans)

include F in
theorem Listed.task {S G : List ℚ} (ha : Listing P.X (large P) l u P.r S G ans)
    (hi : i ∈ ans.tasks) : (i ∈ l ∨ i ∈ u ∨ P.d ≤ P.X.height i) ∧ (i ∈ P.S → i ∈ l) := by
  rw [ha.tasks] at hi
  rcases mem_union.mp hi with hm|hu
  · rcases mem_union.mp hm with hb|hl
    · have hbig := (Contact.large_spec F.geom.large).2.1 _ hb
      exact ⟨.inr (.inr hbig),fun hs => (small_excludes (mem_filter.mp hs).1 hbig).elim⟩
    · exact ⟨.inl hl,fun _ => hl⟩
  · exact ⟨.inr (.inl hu),fun hs => (Outer.not_joint hs (explicit (F.up hu))).elim⟩

end SAP.Joint
