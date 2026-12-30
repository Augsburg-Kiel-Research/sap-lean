/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelCost

@[expose] public section

/-!
# Disjoint vertical bands

An upper boundary strictly below the roof requires a negative
query for each accepted name. Thus the same name cannot appear
above that boundary on any complete height path.
-/
namespace SAP.Quantitative.Trim
open Finset
variable {ι σ W : Type} {D : Survey σ W} {test : Test ι σ} {X : Instance ι}
    {a b c : σ} {l u r roof : ℚ} {x y : W}

theorem Regular.left (h : Regular D test l r a c) (hy : D.Path u r b c y) (hu : u ≤ r) :
    Regular D test l u a b := by
  intro x hx i p q z hl hp hq hr h₁ h₂
  have he (k : ℚ) (hk : k ≤ u) :
      D.passes test a c (D.join x y) i k ↔ D.passes test a b x i k := by
    rw [Survey.passes,D.left hx hy hk,Survey.passes]
  exact (he _ (hq.trans hr)).mp (h _ (D.glue hx hy) i _ _ _ hl hp hq (hr.trans hu)
    ((he _ ((hp.trans hq).trans hr)).mpr h₁) ((he _ hr).mpr h₂))

theorem Regular.right (h : Regular D test l r a c) (hx : D.Path l u a b x) (hu : l ≤ u) :
    Regular D test u r b c := by
  intro y hy i p q z hl hp hq hr h₁ h₂
  have he (k : ℚ) (hk : u ≤ k) :
      D.passes test a c (D.join x y) i k ↔ D.passes test b c y i k := by
    rw [Survey.passes,D.right hx hy hk,Survey.passes]
  exact (he _ (hl.trans hp)).mp (h _ (D.glue hx hy) i _ _ _ (hu.trans hl) hp hq hr
    ((he _ hl).mpr h₁) ((he _ (hl.trans (hp.trans hq))).mpr h₂))

structure Band (D : Survey σ W) (X : Instance ι) (test : Test ι σ) (roof l r : ℚ)
    (a b : σ) (p : Piece ι W) : Prop where
  path : D.Path l r a b p.route
  pack : Regular D test l r a b → D.Pack X test l r a b p
  shut : Regular D test l r a b → r < roof → ∀ i ∈ p.jobs.tasks, ¬ test i r b

variable {p q : Piece ι W}

theorem Band.empty (h : D.Path l r a b x) :
    Band D X test roof l r a b ⟨x,⟨∅,fun _ => 0⟩⟩ :=
  ⟨h,fun _ => Survey.empty h,by simp⟩

theorem Band.forbid (h : Band D X test roof l u a b p)
    (g : Band D X test roof u r b c q) (_hl : l ≤ u) (hr : u ≤ r) (hu : u < roof)
    (he : Regular D test l r a c) {i : ι} (hi : i ∈ p.jobs.tasks)
    (t : ℚ) (ht : u ≤ t) (ht' : t ≤ r)
    (hp : D.passes test a c (D.join p.route q.route) i t) : False := by
  have hh := he.left g.path hr
  have hw := h.pack hh
  have hl' := hw.inside i hi
  have hs := (le_add_of_nonneg_right (a := p.jobs.addr i) (X.pos i).le).trans hl'.2
  have hz : D.passes test a c (D.join p.route q.route) i (p.jobs.addr i) := by
    rw [Survey.passes,D.left h.path g.path hs]
    exact hw.bottom _ hi
  have hm := he _ (D.glue h.path g.path) i _ _ _ hl'.1 hs ht ht' hz hp
  rw [Survey.passes,D.left h.path g.path le_rfl,(D.last h.path).2] at hm
  exact h.shut hh hu i hi hm

variable [LinearOrder ι]
omit [LinearOrder ι] in
theorem Band.disjoint (h : Band D X test roof l u a b p)
    (g : Band D X test roof u r b c q) (hl : l ≤ u) (hr : u ≤ r) (hu : u < roof)
    (he : Regular D test l r a c) : Disjoint p.jobs.tasks q.jobs.tasks := by
  apply disjoint_left.mpr
  intro i hi hj
  have hh := g.pack (he.right h.path hl)
  obtain ⟨hb,ht⟩ := hh.inside i hj
  apply h.forbid g hl hr hu he hi (q.jobs.addr i) hb
    ((le_add_of_nonneg_right (X.pos i).le).trans ht)
  rw [Survey.passes,D.right h.path g.path hb]
  exact hh.bottom _ hj

theorem Band.join (h : Band D X test roof l u a b p)
    (g : Band D X test roof u r b c q) (hl : l ≤ u) (hr : u ≤ r) (hu : u < roof) :
    Band D X test roof l r a c (D.fill p q) := by
  refine ⟨D.glue h.path g.path,fun he => Survey.combine (h.pack (he.left g.path hr))
    (g.pack (he.right h.path hl)) hl hr (h.disjoint g hl hr hu he),?_⟩
  intro he ht i hi hm
  rcases mem_union.mp hi with hi|hi
  · apply h.forbid g hl hr hu he hi r hr le_rfl
    rw [Survey.passes,(D.last (D.glue h.path g.path)).2]
    exact hm
  · exact g.shut (he.right h.path hl) ht _ hi hm

end SAP.Quantitative.Trim
