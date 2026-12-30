/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepCenter
public import SAP.CellsSweepSingle

@[expose] public section

/-! Combine arbitrary per-palette answers. The proof uses unique assignment by lifetime and separation across distinct palettes. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

variable {ι : Type} [DecidableEq ι] {L : Scene ι} {X : Instance ι}
    {R : ℚ} {a : ℕ} {u : Answer ι}

def assemble (b : Answer ι) (f : ℤ → Answer ι) : List ℤ → Answer ι
  | [] => b
  | g::gs => combine (assemble b f gs) (f g).tasks (f g).addr

def Located (L : Scene ι) (X : Instance ι) (R : ℚ) (a : ℕ) (u : Answer ι)
    (gs : List ℤ) (b : Answer ι) :=
  ∀ i ∈ b.tasks, (i ∈ (L.core X u).tasks ∧ b.addr i = (L.core X u).addr i) ∨
    ∃ g ∈ gs, ∃ p ∈ Palette.palette R a g, L.Permit X a g i p ∧ Contains X b i p

theorem Located.safe {gs : List ℤ} {b : Answer ι} {g : ℤ} {i : ι} {p : Cell}
    (hr : 2*R ≤ X.capacity) (h : L.Feasible X R) (hu : L.Center X R u)
    (hl : L.Located X R a u gs b) (hg : g ∉ gs) (hp : p ∈ Palette.palette R a g)
    (ht : L.Permit X a g i p) :
    Cells.Free X (Palette.lo X.capacity) Palette.width b i p := by
  obtain ⟨hn,hs⟩ := hu.safe hr h (Palette.member.mp hp).2 ht
  constructor
  · intro hi
    rcases hl i hi with hh|⟨j,hj,q,_,ht',_⟩
    · exact hn hh.1
    exact hg (ht'.2.2.1.unique ht.2.2.1 ▸ hj)
  intro k hk hm
  rcases hl k hk with ⟨hh,he⟩|⟨j,hj,q,hq,_,h₁,h₂⟩
  · rw [he]
    exact hs k hh hm
  have ha : Palette.Apart X.capacity p q := by
    rcases lt_or_gt_of_ne (show g ≠ j from fun hh => hg (hh ▸ hj)) with h|h
    · exact Palette.across_groups hr h hp hq
    · exact (Palette.across_groups hr h hq hp).symm
  exact ha.imp (fun h => h.trans h₁) (fun h => h₂.trans h)

theorem assemble_correct (hr : 2*R ≤ X.capacity) (h : L.Feasible X R) (hu : L.Center X R u)
    {f : ℤ → Answer ι} (hf : ∀ g, L.OnPalette X R a g (f g)) {gs : List ℤ}
    (hg : gs.Nodup) :
    let b := assemble (L.core X u) f gs
    X.Valid b ∧ L.Located X R a u gs b ∧ X.value b.tasks =
      X.value L.H + X.value L.F + X.value u.tasks +
      ∑ g ∈ gs.toFinset, X.value (f g).tasks := by
  induction gs with
  | nil =>
    simp only [assemble,List.toFinset_nil,sum_empty,add_zero]
    exact ⟨(hu.core_valid hr h).1,fun i hi => .inl ⟨hi,rfl⟩,(hu.core_valid hr h).2⟩
  | cons g gs ih =>
    obtain ⟨hn,hg⟩ := List.nodup_cons.mp hg
    obtain ⟨hv,hl,he⟩ := ih hg
    let b := assemble (L.core X u) f gs
    have hc (i : ι) (hi : i ∈ (f g).tasks) :
        ∃ p, Cells.Free X (Palette.lo X.capacity) Palette.width b i p ∧ Contains X (f g) i p := by
      obtain ⟨p,hp,ht,hu'⟩ := (hf _).2 i hi
      exact ⟨p,hl.safe hr h hu hn hp ht,hu'⟩
    obtain ⟨hv',he'⟩ := combine_valid hv (hf g).1 hc
    rw [assemble]
    refine ⟨hv',?_,?_⟩
    · intro i hi
      rcases mem_union.mp hi with hi|hi
      · rcases hl i hi with ⟨hs,he⟩|⟨j,hj,p,hp,ht,hs⟩
        · exact .inl ⟨hs,by simp only [combine,ite_eq_left hi]; exact he⟩
        exact .inr ⟨j,List.mem_cons_of_mem _ hj,p,hp,ht,by
          simp only [Contains,combine,ite_eq_left hi]; exact hs⟩
      obtain ⟨p,hp,ht,hs⟩ := (hf _).2 i hi
      have hh := (hl.safe hr h hu hn hp ht).1
      exact .inr ⟨g,List.mem_cons_self,p,hp,ht,by
        simp only [Contains,combine,ite_eq_right hh]; exact hs⟩
    · rw [he',he,List.toFinset_cons,sum_insert (by simpa using hn)]
      ring

end Scene
end SAP.Quantitative.Saturation
