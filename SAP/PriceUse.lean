/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceReserve

@[expose] public section

/-! A small task is represented by the cell containing the image of its
inward start. This handles protrusion with one fractional variable. -/
namespace SAP.Quantitative.Price
open Finset
open Tiny (inward inward_fits)
open Position.Layer (side)

noncomputable section
variable {ι : Type} (X : Instance ι) (y : ι → ℝ) (D : ι → Bool) (a : Bool)
    (p : ℚ) (i : ι) {t : ℕ}

def low := image a (D i) p (inward X y (D i) i)
def high := image a (D i) p (inward X y (D i) i + X.height i)

def Big (b : Bundle t) :=
  Reserve p (X.height i) (low X y D a p i) (high X y D a p i) (D i) b

structure Little (u : Place t) : Prop where
  edge : u.1 = D i
  lower : (start p u.2:ℝ) ≤ low X y D a p i
  upper : low X y D a p i < stop p u.2
  small : X.height i ≤ Cells.delta Cutoff.η * width t p

structure Access (u : Place t) : Prop where
  edge : u.1 = D i
  top : (stop p u.2:ℝ) ≤ high X y D a p i + width t p

variable {X y D a p i} {b : Bundle t} {u : Place t} {s : Finset ι} {j : ι}
theorem grows : low X y D a p i < high X y D a p i :=
  increasing _ _ _ (lt_add_of_pos_right _ (X.height_pos i))

theorem Big.access (h : Big X y D a p i b) (hp : 0 < p) (hu : uses p b u) :
    Access X y D a p i u := by
  have hh := Rat.cast_le (K := ℝ) |>.mpr (inside hp hu).2
  exact ⟨hu.1.trans h.edge,by linarith only [hh,h.upper,Rat.cast_pos (K := ℝ) |>.mpr (wd t hp)]⟩

theorem Little.access (h : Little X y D a p i u) : Access X y D a p i u := by
  refine ⟨h.edge,?_⟩
  rw [stop,Rat.cast_add]
  exact add_le_add_left (h.lower.trans grows.le) _

theorem bands (hy : X.Fits s y) (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) (hm : X.Meet i j) (he : D i = D j) :
    high X y D a p i ≤ low X y D a p j ∨ high X y D a p j ≤ low X y D a p i := by
  unfold high low
  rw [he]
  exact ((inward_fits hy (D j)).sep _ hi _ hj hne hm).imp
    (fun h => (increasing _ _ _).monotone h) (fun h => (increasing _ _ _).monotone h)

theorem Big.inside' (hi : Big X y D a p i b) (hu : uses p b u) (hp : 0 < p) :
    low X y D a p i < start p u.2 ∧ (stop p u.2:ℝ) < high X y D a p i := by
  have hw := Rat.cast_pos (K := ℝ) |>.mpr (wd t hp)
  exact ⟨((lt_add_of_pos_right _ hw).trans_le hi.lower).trans_le (Rat.cast_le.mpr (inside hp hu).1),
    (Rat.cast_le.mpr (inside hp hu).2).trans_lt ((lt_add_of_pos_right _ hw).trans_le hi.upper)⟩

theorem Big.separate (hi : Big X y D a p i b) (hu : uses p b u) {c : Bundle t}
    (hj : Big X y D a p j c) (hv : uses p c u) (hp : 0 < p)
    (hy : X.Fits s y) (hs : i ∈ s) (ht : j ∈ s) (hne : i ≠ j) (hm : X.Meet i j) : False := by
  have he := (hu.1.trans hi.edge).symm.trans (hv.1.trans hj.edge)
  obtain ⟨hl,hh⟩ := hi.inside' hu hp
  obtain ⟨rl,rh⟩ := hj.inside' hv hp
  have hf := Rat.cast_lt (K := ℝ) |>.mpr (forward hp u.2)
  rcases bands (D := D) (a := a) (p := p) hy hs ht hne hm he with e|e <;> linarith

theorem Little.separate (hi : Little X y D a p i u)
    (hj : Big X y D a p j b) (hv : uses p b u) (hp : 0 < p)
    (hy : X.Fits s y) (hs : i ∈ s) (ht : j ∈ s) (hne : i ≠ j) (hm : X.Meet i j) : False := by
  have he := hi.edge.symm.trans (hv.1.trans hj.edge)
  obtain ⟨hl,hh⟩ := hj.inside' hv hp
  rcases bands (D := D) (a := a) (p := p) hy hs ht hne hm he with e|e
  · exact hl.not_ge ((hi.lower.trans grows.le).trans e)
  · exact hh.not_ge (e.trans hi.upper.le)

end
end SAP.Quantitative.Price
