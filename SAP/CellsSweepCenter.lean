/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepSafe

@[expose] public section

/-! The explicit labels and all open-gap solutions form one base packing. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

variable {ι : Type} [DecidableEq ι] {L : Scene ι} {X : Instance ι}
    {R : ℚ} {a : ℕ} {g : ℤ} {p : Cell} {i j : ι} {b : Answer ι}

structure Center (L : Scene ι) (X : Instance ι) (R : ℚ) (b : Answer ι) : Prop where
  valid : X.Valid b
  openGap : ∀ i ∈ b.tasks, ¬L.Meets X i
  bounds : ∀ i ∈ b.tasks, R ≤ b.addr i ∧ b.addr i + X.height i ≤ X.capacity-R

theorem Center.not_explicit (h : L.Feasible X R) (hb : L.Center X R b) (hi : i ∈ b.tasks) :
    i ∉ (L.labels X).tasks := by
  intro hi'
  apply hb.openGap i hi
  rcases mem_union.mp hi' with hi'|hi'
  · exact ⟨i,hi',X.valid i,X.valid i⟩
  exact (h.neighbors _ hi').2

def core (L : Scene ι) (X : Instance ι) (b : Answer ι) := combine (L.labels X) b.tasks b.addr

theorem Center.core_valid (hr : 2*R ≤ X.capacity) (h : L.Feasible X R) (hb : L.Center X R b) :
    X.Valid (L.core X b) ∧ X.value (L.core X b).tasks =
      X.value L.H + X.value L.F + X.value b.tasks := by
  rw [← h.value]
  apply combine_valid (lo := b.addr) (w := X.height) (h.valid hr) hb.valid
  intro i hi
  refine ⟨i,⟨hb.not_explicit h hi,?_⟩,le_rfl,le_rfl⟩
  intro j hj hm
  rcases mem_union.mp hj with hj|hj
  · exact False.elim (hb.openGap i hi ⟨j,hj,hm⟩)
  simp only [labels,floor_stored h hj]
  obtain ⟨hl,hu⟩ := hb.bounds _ hi
  have ht := (h.body _ hj).2.1
  unfold r
  split
  · left; linarith only [hu,ht]
  exact .inr (ht.trans hl)

theorem Center.safe (hr : 2*R ≤ X.capacity) (h : L.Feasible X R) (hb : L.Center X R b)
    (hp : mesh.right p.2 ≤ R) (hf : L.Permit X a g i p) :
    Cells.Free X (Palette.lo X.capacity) Palette.width (L.core X b) i p := by
  obtain ⟨hn,hs⟩ := h.safe hr hp hf
  refine ⟨fun hi => (mem_union.mp hi).elim hn (fun hi' => hb.openGap _ hi' hf.meets),?_⟩
  intro j hj hm
  rcases mem_union.mp hj with hj|hj
  · simpa only [core,combine,ite_eq_left hj] using hs _ hj hm
  simp only [core,combine,ite_eq_right (hb.not_explicit h hj)]
  obtain ⟨hl,hu⟩ := hb.bounds _ hj
  exact (Palette.stored hr hp).2.2.imp (fun he => he.trans hl) (fun he => hu.trans he)

theorem center_gap [Fintype ι] {k : ℕ} {ids : List ι} {hn : ids.Nodup} {all : ∀ i, i ∈ ids}
    (hb : b ∈ Cutoff.gapAnswers X k ids hn all L.H) :
    L.Center X (Cutoff.radius X k) b := by
  have hg := Gap.valid (Cutoff.trial k X.cap_pos).1 ids hn all (Gap.clear X L.H univ) _ hb
  have hr : Cutoff.radius X k ≤ Cutoff.side X k := (Cutoff.residual_bounds X k ∅).1
  refine ⟨hg.valid,?_,?_⟩
  · rintro i hi ⟨j,hj,hm⟩
    exact (mem_filter.mp (hg.sub hi)).2 ⟨j,mem_filter.mpr ⟨hj,hm⟩⟩
  exact fun i hi => ⟨hr.trans (hg.range i hi).1,
    (hg.range i hi).2.trans (sub_le_sub_left hr _)⟩

end Scene
end SAP.Quantitative.Saturation
