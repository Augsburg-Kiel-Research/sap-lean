/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepGeometry

@[expose] public section

/-! Whole-cell permissions protect the explicit placements at all common times. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section


namespace Scene
open Cells

variable {ι : Type} [DecidableEq ι] {L : Scene ι} {X : Instance ι}
    {R : ℚ} {a : ℕ} {g : ℤ} {p : Cell} {i j : ι}

theorem floor_stored (h : L.Feasible X R) (hj : j ∈ L.F) :
    L.address X j = (if L.a then r X j - L.bottom j else L.bottom j) :=
  by simp [address,base,(h.neighbors _ hj).1]

theorem tall_clear (hj : j ∈ L.H) (h : mesh.right p.2 ≤ L.space X p.1 j) :
    Palette.lo X.capacity p + Palette.width p ≤ L.address X j ∨
    L.address X j + X.height j ≤ Palette.lo X.capacity p := by
  rcases Palette.endpoints (C := X.capacity) p with ⟨e,_,he⟩|⟨e,he,_⟩
  · left
    rw [he]
    rw [e] at h
    cases ha : L.a <;> simpa [address,base,hj,ha,space,cover] using h
  · right
    rw [he]
    rw [e] at h
    cases ha : L.a <;> simp [address,base,hj,ha,space,cover,r] at h ⊢ <;> linarith only [h]

theorem floor_clear (hr : 2*R ≤ X.capacity) (h : L.Feasible X R) (hj : j ∈ L.F)
    (hp : mesh.right p.2 ≤ R)
    (hc : p.1 = L.a → mesh.right p.2 ≤ L.bottom j ∨ L.edge j ≤ mesh.left p.2) :
    Palette.lo X.capacity p + Palette.width p ≤ L.address X j ∨
    L.address X j + X.height j ≤ Palette.lo X.capacity p := by
  obtain ⟨_,hb,ht⟩ := h.body j hj
  rw [floor_stored h hj]
  rcases Palette.endpoints (C := X.capacity) p with ⟨e,hl,he⟩|⟨e,hl,he⟩
  · rw [he,hl]
    cases ha : L.a
    · exact (hc (e.trans ha.symm)).imp id (fun h => ht.trans h)
    · left; simp only [ite_true,r]; linarith only [hb,hp,hr]
  rw [he,hl]
  cases ha : L.a
  · right; simp only [Bool.false_eq_true,ite_false]; linarith only [hb,hp,hr]
  · simp only [ite_true,r]
    rcases hc (e.trans ha.symm) with h|h
    · right; linarith only [h]
    · left; linarith only [h,ht]

theorem Feasible.safe (hr : 2*R ≤ X.capacity) (h : L.Feasible X R)
    (hp : mesh.right p.2 ≤ R) (hf : L.Permit X a g i p) :
    Cells.Free X (Palette.lo X.capacity) Palette.width (L.labels X) i p := by
  refine ⟨fun h => (mem_union.mp h).elim hf.1 hf.2.1,?_⟩
  intro j hj hm
  rcases mem_union.mp hj with hj|hj
  · exact tall_clear hj (hf.2.2.2.1 _ hj hm)
  · exact floor_clear hr h hj hp (fun e => hf.2.2.2.2 e _ hj hm)

end Scene
end
end SAP.Quantitative.Saturation
