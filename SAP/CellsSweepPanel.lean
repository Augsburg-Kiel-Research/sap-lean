/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepRestore

@[expose] public section

/-! A table entry with prescribed boundary vertices determines all labels whose witnesses lie below the current threshold. -/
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


structure Panel (T : Schedule X m) (R : ℚ) (M : Menu ι) (q : ℕ → Frame ι)
    (l u : ℕ) (p b : Fence ι) (c y : ℚ) : Prop extends Strip T R M q l u where
  range : l ≤ u ∧ u < m
  start : (q l).src T = p
  stop : (q u).dst T = b
  high : ∀ t, l ≤ t → t ≤ u → y ≤ (q t).slack
  large : ∀ t, l ≤ t → t ≤ u → ∀ f ∈ (q t).floor, c ≤ X.height f.tag.id

namespace Panel
variable (h : Panel T R M q l u p b' c y)
include h

theorem marks (hl : l ≤ t) (hu : t ≤ u) (hd : d ∈ (q t).tall) (hv : d.label.v < y) :
    d ∈ inherited T p b' y t := by
  have hh := (h.checked _ hl hu).tall _ hd
  have ht := hh.here
  rw [h.dated _ hl hu] at ht
  have he : d.witness < l ∨ u < d.witness := by
    by_contra! h'
    have hw := (h.checked _ h'.1 h'.2).tall _ (h.tall hl hu hd h'.1 h'.2 hh.located)
    exact hv.not_ge ((h.high _ h'.1 h'.2).trans_eq (hw.attained (h.dated _ h'.1 h'.2)))
  refine mem_filter.mpr ⟨mem_union.mpr ?_,ht,hv⟩
  rcases he with he|he
  · rw [← h.start]
    have hb := hh.located.1.trans_lt he
    exact .inl (mem_filter.mpr ⟨h.tall hl hu hd le_rfl h.range.1 ⟨hb.le,hl.trans ht.2⟩,
      hb.trans_eq (h.dated _ le_rfl h.range.1).symm⟩)
  rw [← h.stop]
  have hb := he.trans_le hh.located.2
  exact .inr (mem_filter.mpr ⟨h.tall hl hu hd h.range.1 le_rfl ⟨ht.1.trans hu,hb.le⟩,
    (h.dated _ h.range.1 le_rfl).trans_lt hb⟩)

theorem bodies (hl : l ≤ t) (hu : t ≤ u) (hf : f ∈ (q t).floor) (hv : f.tag.label.u < y) :
    f.tag ∈ older p b' y t := by
  have hh := (h.checked _ hl hu).floor _ hf
  have ht := hh.active
  rw [h.dated _ hl hu] at ht
  have hb := hh.born.trans hh.located.1
  have hd := hh.located.2.trans_lt hh.dies.1
  have he : f.tag.witness < l ∨ u < f.tag.witness := by
    by_contra! h'
    obtain ⟨z,hz,he⟩ := h.floor hl hu hf h'.1 h'.2 hb hd
    have hw := (h.checked _ h'.1 h'.2).floor _ hz
    have hs := (hw.attained (by rw [h.dated _ h'.1 h'.2,he])).1
    rw [he] at hs
    exact hv.not_ge ((h.high _ h'.1 h'.2).trans_eq hs)
  refine mem_filter.mpr ⟨mem_union.mpr ?_,ht.1,ht.2,hv⟩
  rcases he with he|he
  · rw [←h.start]
    obtain ⟨z,hz,he'⟩ := h.floor hl hu hf le_rfl h.range.1 (hb.trans he.le) (hl.trans_lt ht.2)
    have hm : z.src ∈ ((q l).src T).floor := mem_image.mpr
      ⟨_,mem_filter.mpr ⟨hz,by rw [he',h.dated _ le_rfl h.range.1]; omega⟩,rfl⟩
    exact .inl (mem_image.mpr ⟨_,hm,he'⟩)
  rw [←h.stop]
  obtain ⟨z,hz,he'⟩ := h.floor hl hu hf h.range.1 le_rfl (ht.1.trans hu) (he.trans hd)
  have hm : z.dst ∈ ((q u).dst T).floor := mem_image.mpr
    ⟨_,mem_filter.mpr ⟨hz,by rw [he',h.dated _ h.range.1 le_rfl]; omega⟩,rfl⟩
  exact .inr (mem_image.mpr ⟨_,hm,he'⟩)

end Panel

end Scene
end SAP.Quantitative.Saturation
