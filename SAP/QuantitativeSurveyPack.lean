/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSurvey

@[expose] public section

/-!
# Disjoint vertical placements on a path

A placement is certified by checking both endpoints on the path.
All placements and rewards survive composition of adjacent sections.
-/
namespace SAP.Quantitative.Trim
open Finset
variable {ι σ W : Type}

structure Piece (ι W : Type) where
  route : W
  jobs : Answer ι

abbrev Test (ι σ : Type) := ι → ℚ → σ → Bool

namespace Survey
variable (D : Survey σ W) (X : Instance ι) (test : Test ι σ)

def score (p : Piece ι W) := D.pay p.route + X.value p.jobs.tasks

def fill [LinearOrder ι] (p q : Piece ι W) : Piece ι W :=
  ⟨D.join p.route q.route,Rows.join p.jobs q.jobs⟩

def passes (a b : σ) (x : W) (i : ι) (l : ℚ) := test i l (D.atHeight a b x l) = true

structure Pack (l r : ℚ) (a b : σ) (p : Piece ι W) : Prop where
  path : D.Path l r a b p.route
  inside : ∀ i ∈ p.jobs.tasks, l ≤ p.jobs.addr i ∧ p.jobs.addr i + X.height i ≤ r
  bottom : ∀ i ∈ p.jobs.tasks, D.passes test a b p.route i (p.jobs.addr i)
  top : ∀ i ∈ p.jobs.tasks, D.passes test a b p.route i (p.jobs.addr i + X.height i)
  apart : ∀ i ∈ p.jobs.tasks, ∀ j ∈ p.jobs.tasks, i ≠ j →
    p.jobs.addr i + X.height i ≤ p.jobs.addr j ∨ p.jobs.addr j + X.height j ≤ p.jobs.addr i

variable {D X test} {l u r : ℚ} {a b c : σ} {p q : Piece ι W} {x : W} {i : ι}

theorem empty (h : D.Path l r a b x) : D.Pack X test l r a b ⟨x,⟨∅,fun _ => 0⟩⟩ :=
  ⟨h,by simp,by simp,by simp,by simp⟩

theorem single (h : D.Path l r a b x) (he : l + X.height i = r)
    (hl : test i l a) (hr : test i r b) :
    D.Pack X test l r a b ⟨x,⟨{i},fun _ => l⟩⟩ := by
  refine ⟨h,?_,?_,?_,?_⟩ <;> simp [passes,he,(D.first h).2,(D.last h).2,hl,hr]

variable [LinearOrder ι]

theorem score_fill (D : Survey σ W) (X : Instance ι)
    (hd : Disjoint p.jobs.tasks q.jobs.tasks) :
    D.score X (D.fill p q) = D.score X p + D.score X q := by
  have he : X.value (p.jobs.tasks ∪ q.jobs.tasks) = X.value p.jobs.tasks + X.value q.jobs.tasks :=
    sum_union hd
  simp only [score,fill,Rows.join,D.add,he]
  ring

theorem combine (h : D.Pack X test l u a b p) (g : D.Pack X test u r b c q)
    (hl : l ≤ u) (hr : u ≤ r) (hd : Disjoint p.jobs.tasks q.jobs.tasks) :
    D.Pack X test l r a c (D.fill p q) := by
  have left (i : ι) (hi : i ∈ p.jobs.tasks) : (D.fill p q).jobs.addr i = p.jobs.addr i :=
    ite_eq_left hi
  have right (i : ι) (hi : i ∈ q.jobs.tasks) : (D.fill p q).jobs.addr i = q.jobs.addr i :=
    ite_eq_right (disjoint_left.mp hd.symm hi)
  refine ⟨D.glue h.path g.path,?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with he | he
    · rw [left _ he]
      exact ⟨(h.inside i he).1,(h.inside i he).2.trans hr⟩
    · rw [right _ he]
      exact ⟨hl.trans (g.inside i he).1,(g.inside i he).2⟩
  · intro i hi
    rcases mem_union.mp hi with he | he
    · rw [left _ he]
      have hu := (le_add_of_nonneg_right (a := p.jobs.addr i) (X.pos i).le).trans (h.inside i he).2
      simpa only [passes,fill,D.left h.path g.path hu] using h.bottom i he
    · rw [right _ he]
      simpa only [passes,fill,D.right h.path g.path (g.inside i he).1] using g.bottom i he
  · intro i hi
    rcases mem_union.mp hi with he | he
    · rw [left _ he]
      simpa only [passes,fill,D.left h.path g.path (h.inside i he).2] using h.top i he
    · rw [right _ he]
      have hu := (g.inside i he).1.trans (le_add_of_nonneg_right (X.pos i).le)
      simpa only [passes,fill,D.right h.path g.path hu] using g.top i he
  · intro i hi j hj ne
    rcases mem_union.mp hi with he | he <;> rcases mem_union.mp hj with hf | hf
    · rw [left _ he,left _ hf]; exact h.apart _ he _ hf ne
    · rw [left _ he,right _ hf]; exact Or.inl ((h.inside i he).2.trans (g.inside j hf).1)
    · rw [right _ he,left _ hf]; exact Or.inr ((h.inside j hf).2.trans (g.inside i he).1)
    · rw [right _ he,right _ hf]; exact g.apart _ he _ hf ne

end Survey
end SAP.Quantitative.Trim
