/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepZero
public import SAP.CellsSweepReport

@[expose] public section

/-! The local row test is decidable on a bounded interval. A singleton reads both palettes directly from the current frame. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [DecidableEq ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


instance decPanel (T : Schedule X m) (R : ℚ) (M : Menu ι) (q : ℕ → Frame ι) (l u : ℕ)
    (p b : Fence ι) (x y : ℚ) : Decidable (Panel T R M q l u p b x y) := by
  let ok := l ≤ u ∧ u < m ∧ (q l).src T = p ∧ (q u).dst T = b ∧
    (∀ t ∈ Icc l u, (q t).t = t ∧ (q t).Valid T R M ∧ y ≤ (q t).slack ∧
      ∀ f ∈ (q t).floor, x ≤ X.height f.tag.id) ∧
    ∀ t ∈ Ico l u, (q t).dst T = (q (t+1)).src T
  haveI : Decidable ok := by unfold ok; infer_instance
  apply decidable_of_iff ok
  constructor
  · rintro ⟨hl,hu,hs,he,hv,hc⟩
    exact ⟨⟨fun _ h h' => (hv _ (mem_Icc.mpr ⟨h,h'⟩)).1,
      fun _ h h' => (hv _ (mem_Icc.mpr ⟨h,h'⟩)).2.1,fun _ h h' => hc _ (mem_Ico.mpr ⟨h,h'⟩)⟩,
      ⟨hl,hu⟩,hs,he,fun _ h h' => (hv _ (mem_Icc.mpr ⟨h,h'⟩)).2.2.1,
      fun _ h h' => (hv _ (mem_Icc.mpr ⟨h,h'⟩)).2.2.2⟩
  intro h
  refine ⟨h.range.1,h.range.2,h.start,h.stop,?_,?_⟩
  · intro t ht
    obtain ⟨hl,hu⟩ := mem_Icc.mp ht
    exact ⟨h.dated _ hl hu,h.checked _ hl hu,h.high _ hl hu,h.large _ hl hu⟩
  intro t ht
  exact h.link _ (mem_Ico.mp ht).1 (mem_Ico.mp ht).2

def Frame.info (T : Schedule X m) (y : ℚ) (e : Frame ι) : Reading ι :=
  ⟨e.tall.filter fun d => d.label.v < y,
   (e.floor.filter fun f => Here T f.tag.id e.t ∧ f.tag.label.u < y).image Crossing.tag⟩

theorem projection_info {T : Schedule X m} {R : ℚ} :
    ((L.projection T R w (cutoff a g) t).info T (level a (g+1))).Good T L a g t := by
  constructor
  · dsimp only [Frame.info]
    rw [image_image]
    exact projection_current
  intro p
  rw [←projection_open (w := w) (R := R)]
  simp only [Frame.info,Reading.free,Frame.isOpen,mem_filter,forall_mem_image,and_imp]

theorem projected_ordinary {T : Schedule X m} {R : ℚ} :
    ((L.projection T R w x t).tall.Nonempty ∧ (L.projection T R w x t).slack < y) ↔
      L.Ordinary T R y t := by
  constructor
  · rintro ⟨⟨d,hd⟩,hs⟩
    obtain ⟨A,hA,_⟩ := projection_tall.mp hd
    exact ⟨⟨A,hA⟩,hs⟩
  rintro ⟨⟨A,hA⟩,hs⟩
  exact ⟨⟨_,projection_tall.mpr ⟨A,hA,rfl⟩⟩,hs⟩

end Scene
end SAP.Quantitative.Saturation
