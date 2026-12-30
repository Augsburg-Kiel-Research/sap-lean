/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Payments

@[expose] public section

/-! Fragments of a horizontal line are the components of a finite union of
closed rational intervals. Only their endpoints can be extremal. -/
namespace SAP.Dissection
open Finset

structure Span where
  lo : ℚ
  hi : ℚ
  valid : lo ≤ hi
  deriving DecidableEq

namespace Span

def Has (s : Span) (x : ℚ) := s.lo ≤ x ∧ x ≤ s.hi

instance (s : Span) (x : ℚ) : Decidable (s.Has x) := by unfold Has; infer_instance

theorem left (s : Span) : s.Has s.lo := ⟨le_rfl,s.valid⟩
theorem right (s : Span) : s.Has s.hi := ⟨s.valid,le_rfl⟩

def Between (x y z : ℚ) := x ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ x

variable {x y z t : ℚ} {s : Span}

theorem convex (hx : s.Has x) (hy : s.Has y) (hz : Between x y z) : s.Has z := by
  rcases hz with h|h
  · exact ⟨hx.1.trans h.1,h.2.trans hy.2⟩
  · exact ⟨hy.1.trans h.1,h.2.trans hx.2⟩

theorem endpoint_or_contains {r : Span} (h : s.Has x) (k : r.Has x)
    (hl : ¬r.Has s.lo) (hr : ¬r.Has s.hi) :
    r.lo > s.lo ∧ r.hi < s.hi := by
  exact ⟨lt_of_not_ge (fun e => hl ⟨e,h.1.trans k.2⟩),
    lt_of_not_ge (fun e => hr ⟨k.1.trans h.2,e⟩)⟩

def component (f : ℚ → Prop) (x : ℚ) := {y : ℚ | ∀ z, Between x y z → f z}

variable {f : ℚ → Prop}

theorem base (h : f x) : x ∈ component f x := by
  intro z hz
  have : z = x := by rcases hz with h|h <;> exact le_antisymm h.2 h.1
  rwa [this]

theorem covered (h : y ∈ component f x) : f y := by
  rcases le_total x y with h'|h'
  · exact h y (.inl ⟨h',le_rfl⟩)
  · exact h y (.inr ⟨le_rfl,h'⟩)

theorem flip (h : y ∈ component f x) : x ∈ component f y := fun z hz => h z hz.symm

theorem chain (h : y ∈ component f x) (k : z ∈ component f y) :
    z ∈ component f x := by
  intro t ht
  rcases ht with e|e <;> rcases le_total t y with a|a
  · exact h t (.inl ⟨e.1,a⟩)
  · exact k t (.inl ⟨a,e.2⟩)
  · exact k t (.inr ⟨e.1,a⟩)
  · exact h t (.inr ⟨a,e.2⟩)

theorem same (h : z ∈ component f x) (k : z ∈ component f y) :
    component f x = component f y := by
  ext t
  exact ⟨fun ht => chain (chain k (flip h)) ht,fun ht => chain (chain h (flip k)) ht⟩

theorem closed {ends : Finset ℚ} (hf : ∀ y, f y →
    ∃ a ∈ ends, ∃ b ∈ ends, a ≤ y ∧ y ≤ b ∧ ∀ z, a ≤ z → z ≤ b → f z)
    (hx : f x) : ∃ r : Span, ∀ y, y ∈ component f x ↔ r.Has y := by
  classical
  let e := ends.filter (· ∈ component f x)
  have extend (y) (hy : y ∈ component f x) : ∃ a ∈ e, ∃ b ∈ e, a ≤ y ∧ y ≤ b := by
    obtain ⟨a,ha,b,hb,hl,hr,h⟩ := hf _ (covered hy)
    have h' (z) (l : a ≤ z) (r : z ≤ b) : z ∈ component f x :=
      chain hy (fun t ht => by
        rcases ht with ht|ht
        · exact h t (hl.trans ht.1) (ht.2.trans r)
        · exact h t (l.trans ht.1) (ht.2.trans hr))
    exact ⟨a,mem_filter.mpr ⟨ha,h' a le_rfl (hl.trans hr)⟩,b,
      mem_filter.mpr ⟨hb,h' b (hl.trans hr) le_rfl⟩,hl,hr⟩
  obtain ⟨a,ha,_⟩ := extend _ (base hx)
  have ne : e.Nonempty := ⟨a,ha⟩
  refine ⟨⟨e.min' ne,e.max' ne,e.min'_le _ (e.max'_mem ne)⟩,fun y => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨b,hb,c,hc,h,k⟩ := extend _ hy
    exact ⟨(e.min'_le _ hb).trans h,k.trans (e.le_max' _ hc)⟩
  · intro h
    have low := (mem_filter.mp (e.min'_mem ne)).2
    have high := (mem_filter.mp (e.max'_mem ne)).2
    change e.min' ne ≤ y ∧ y ≤ e.max' ne at h
    refine chain low (fun z hz => chain (flip low) high z (.inl ?_))
    rcases hz with h' | h'
    · exact ⟨h'.1,h'.2.trans h.2⟩
    · exact ⟨h.1.trans h'.1,h'.2.trans (h.1.trans h.2)⟩

end Span
end SAP.Dissection
