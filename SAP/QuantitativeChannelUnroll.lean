/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelTest

@[expose] public section

/-!
# Projecting a height-path solution back to one time tile
-/
namespace SAP.Quantitative.Trim.Scene
open Finset Tile Rows Time
variable {ι : Type} [LinearOrder ι] [Fintype ι]
    (A : Scene ι) (X : Instance ι) (all : Finset ι)

def unroll (w : Answer ι) : Answer ι :=
  ⟨w.tasks,fun i => if A.d.forward then A.left.origin + w.addr i
    else A.left.origin - (w.addr i + X.height i)⟩

def output (w : Piece ι (Route ι)) : Tile ι :=
  ⟨A.l.1,A.r.1,Rows.join (build (line w.route)).a (A.unroll X w.jobs)⟩

def Valid (w : Piece ι (Route ι)) :=
  (A.D X all).Pack X (A.test X all) (-A.margin X all) (A.margin X all)
    (A.start X all) (A.finish X all) w

variable {A X all} {w : Piece ι (Route ι)}

theorem Valid.windows (h : A.Valid X all w) (hc : A.Correct X) :
    let a := (build (line w.route)).a
    let u := A.unroll X w.jobs
    Windows.InWindows X (lower X a) (upper X a) u.tasks (fun i => u.addr i) := by
  let a := (build (line w.route)).a
  let u := A.unroll X w.jobs
  have hh : A.Complete X all w.route := h.path
  have hw (i : ι) (hi : i ∈ w.jobs.tasks) :
      lower X a i ≤ u.addr i ∧ u.addr i + X.height i ≤ upper X a i := by
    obtain ⟨_,h₁,h₂⟩ := hh.window hc (h.bottom _ hi)
    obtain ⟨_,h₃,h₄⟩ := hh.window hc (h.top _ hi)
    unfold u unroll a
    simp only [Channel.coord,Channel.origin,left,Zone.coord] at h₁ h₂ h₃ h₄ ⊢
    split <;> rename_i hd
    · simp only [hd,ite_true] at h₁ h₄
      exact ⟨h₁,by linarith only [h₄]⟩
    · simp [hd] at h₃ h₂
      exact ⟨h₃,by linarith only [h₂]⟩
  refine ⟨⟨fun i hi => Rat.cast_nonneg.mpr ((limits X a i).1.trans (hw i hi).1),?_,?_⟩,?_⟩
  · intro i hi
    rw [← Rat.cast_add]
    exact Rat.cast_le.mpr ((hw _ hi).2.trans (limits X a i).2)
  · intro i hi j hj ne _
    rw [← Rat.cast_add,← Rat.cast_add,Rat.cast_le,Rat.cast_le]
    simp only [unroll]
    split <;> rcases h.apart _ hi _ hj ne with hs|hs
    · left; linarith only [hs]
    · right; linarith only [hs]
    · right; linarith only [hs]
    · left; linarith only [hs]
  · intro i hi
    rw [← Rat.cast_add]
    exact ⟨Rat.cast_le.mpr (hw i hi).1,Rat.cast_le.mpr (hw i hi).2⟩

end SAP.Quantitative.Trim.Scene
