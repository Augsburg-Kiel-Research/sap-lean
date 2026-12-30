/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepInflate

@[expose] public section

/-! Answers from disjoint runs use disjoint times. At different ranks both the selected names and their whole cells are disjoint. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable {M : Menu ι} {d : TallTag ι} {e : Frame ι} {f z : Crossing ι}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ} {x : ℚ}

variable {q : ℕ → Frame ι} {s : ℕ} {v : FloorTag ι}

variable {c y : ℚ} {p b' : Fence ι}

variable {v' : ℕ} {b₁ b₂ : Answer ι}


structure Certified (T : Schedule X m) (L : Scene ι) (R : ℚ) (a : ℕ) (g : ℤ)
    (l v : ℕ) (b : Answer ι) : Prop where
  valid : X.Valid b
  range : ∀ i ∈ b.tasks, l ≤ T.first i ∧ T.last i < v
  placed : ∀ i ∈ b.tasks,
    (¬L.Meets X i ∧ R ≤ b.addr i ∧ b.addr i + X.height i ≤ X.capacity-R) ∨
    ∃ k ≥ g, ∃ p ∈ Palette.palette R a k, L.Permit X a k i p ∧ Contains X b i p

def concat (b₁ b₂ : Answer ι) := combine b₁ b₂.tasks b₂.addr

namespace Certified

omit [DecidableEq ι] in
theorem empty : L.Certified T R a g l v' Instance.skip :=
  ⟨X.skip_valid,by simp [Instance.skip],by simp [Instance.skip]⟩

theorem append (h₁ : L.Certified T R a g l s b₁) (h₂ : L.Certified T R a g s v' b₂)
    (hl : l ≤ s) (hu : s ≤ v') :
    L.Certified T R a g l v' (concat b₁ b₂) ∧
    X.value (concat b₁ b₂).tasks = X.value b₁.tasks + X.value b₂.tasks := by
  have ne (i) (hi : i ∈ b₂.tasks) (j) (hj : j ∈ b₁.tasks) : ¬ X.Meet i j := by
    intro hm
    exact ((h₁.range _ hj).2.trans_le (h₂.range _ hi).1).not_ge ((Path.Board.meet_iff T _ _).mpr hm).1
  have no (i) (hi : i ∈ b₂.tasks) : i ∉ b₁.tasks :=
    fun h => ne i hi _ h ⟨X.valid _,X.valid _⟩
  obtain ⟨hv,he⟩ := combine_valid (lo := b₂.addr) (w := X.height) h₁.valid h₂.valid
    (fun i hi => ⟨i,⟨no i hi,fun j hj h => (ne i hi j hj h).elim⟩,le_rfl,le_rfl⟩)
  refine ⟨⟨hv,?_,?_⟩,he⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact ⟨(h₁.range _ hi).1,(h₁.range _ hi).2.trans_le hu⟩
    exact ⟨hl.trans (h₂.range _ hi).1,(h₂.range _ hi).2⟩
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · simpa only [concat,Contains,combine,ite_eq_left hi] using h₁.placed i hi
  simpa only [concat,Contains,combine,ite_eq_right (no i hi)] using h₂.placed i hi

theorem promote (hc : 2*R ≤ X.capacity) (h₁ : L.Certified T R a (g+1) l v' b₁)
    (h₂ : L.OnPalette X R a g b₂)
    (hi : ∀ i ∈ b₂.tasks, l ≤ T.first i ∧ T.last i < v') :
    L.Certified T R a g l v' (concat b₁ b₂) ∧
    X.value (concat b₁ b₂).tasks = X.value b₁.tasks + X.value b₂.tasks := by
  have no (i) (hi : i ∈ b₂.tasks) : i ∉ b₁.tasks := by
    intro hj
    obtain ⟨p,hp,ht,_⟩ := h₂.2 i hi
    rcases h₁.placed _ hj with he|⟨k,hk,p',_,ht',_⟩
    · exact he.1 ht.meets
    have := ht.2.2.1.unique ht'.2.2.1
    omega
  have free (i) (he : i ∈ b₂.tasks) :
      ∃ p, Cells.Free X (Palette.lo X.capacity) Palette.width b₁ i p ∧ Contains X b₂ i p := by
    obtain ⟨p,hp,_,hh⟩ := h₂.2 i he
    refine ⟨p,⟨no i he,?_⟩,hh⟩
    intro j hj _
    rcases h₁.placed _ hj with ⟨_,hl,hu⟩|⟨k,hk,p',hp',_,hl,hu⟩
    · exact (Palette.stored hc (Palette.member.mp hp).2).2.2.imp
        (fun h => h.trans hl) (fun h => hu.trans h)
    exact (Palette.across_groups hc hk hp hp').imp (fun h => h.trans hl) (fun h => hu.trans h)
  obtain ⟨hv,he⟩ := combine_valid h₁.valid h₂.1 free
  refine ⟨⟨hv,fun i hi' => (mem_union.mp hi').elim (h₁.range i) (hi i),?_⟩,he⟩
  intro i hi'
  rcases mem_union.mp hi' with hj|hj
  · simp only [concat,combine,Contains,ite_eq_left hj]
    rcases h₁.placed i hj with he|⟨k,hk,he⟩
    · exact .inl he
    exact .inr ⟨k,by omega,he⟩
  simp only [concat,combine,Contains,ite_eq_right (no i hj)]
  exact .inr ⟨g,le_rfl,h₂.2 i hj⟩

theorem finish (h : L.Feasible X R) (hc : 2*R ≤ X.capacity)
    (hb : L.Certified T R a g l v' b₁) : X.Valid (L.core X b₁) ∧
    X.value (L.core X b₁).tasks = X.value L.H + X.value L.F + X.value b₁.tasks := by
  rw [← h.value]
  apply combine_valid (lo := b₁.addr) (w := X.height) (h.valid hc) hb.valid
  intro i hi
  refine ⟨i,?_,le_rfl,le_rfl⟩
  rcases hb.placed i hi with ⟨hn,hl,hu⟩|⟨g,_,p,hp,ht,hl,hu⟩
  · constructor
    · intro he
      apply hn
      rcases mem_union.mp he with hj|hj
      · exact ⟨i,hj,X.valid i,X.valid i⟩
      exact (h.neighbors _ hj).2
    intro j hj hm
    rcases mem_union.mp hj with hj|hj
    · exact False.elim (hn ⟨_,hj,hm⟩)
    simp only [labels,floor_stored h hj]
    obtain ⟨_,ht,_⟩ := h.body _ hj
    unfold r
    split
    · left; linarith only [hu,ht]
    exact .inr (ht.trans hl)
  obtain ⟨hn,hs⟩ := h.safe hc (Palette.member.mp hp).2 ht
  exact ⟨hn,fun j hj hm => (hs _ hj hm).imp (fun he => hu.trans he) (fun he => he.trans hl)⟩

end Certified

end Scene
end SAP.Quantitative.Saturation
