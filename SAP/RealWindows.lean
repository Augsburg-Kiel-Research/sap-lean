/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Snap

@[expose] public section

namespace SAP.Contact.Drawing
open Dissection Finset
noncomputable section

abbrev Point := ℝ × ℝ

structure Cell where
  l : ℝ
  r : ℝ
  d : ℝ
  u : ℝ
  lr : l ≤ r
  du : d ≤ u

def Cell.box (c : Cell) : Set Point := Set.Icc c.l c.r ×ˢ Set.Icc c.d c.u
def Cell.flat (c : Cell) := c.l = c.r ∨ c.d = c.u

def Window.ends (w : Window) : Finset ℚ := {w.x.lo,w.x.hi,w.y.lo,w.y.hi}

namespace Axis
variable (f : Axis) (E : Finset ℚ)

def cell (w : Window) : Cell :=
  ⟨f.map w.x.lo,f.map w.x.hi,f.map w.y.lo,f.map w.y.hi,
    f.strict.monotone w.x.valid, f.strict.monotone w.y.valid⟩

def window (b : Cell) : Window := ⟨f.span E b.l b.r,f.span E b.d b.u⟩

theorem point {w : Window} {x y : ℚ} :
    (f.map x,f.map y) ∈ (f.cell w).box ↔ w.on x y := by
  simp only [cell,Cell.box,Set.mem_prod,Set.mem_Icc,Window.on,Span.Has,f.strict.le_iff_le]

theorem intersects (b : Cell) {w : Window} (he : w.ends ⊆ E) :
    (∃ x y, (f.window E b).on x y ∧ w.on x y) ↔
      ∃ z ∈ b.box, z ∈ (f.cell w).box := by
  have hx := f.span_hit E b.lr (v := w.x) (he (by simp [Window.ends])) (he (by simp [Window.ends]))
  have hy := f.span_hit E b.du (v := w.y) (he (by simp [Window.ends])) (he (by simp [Window.ends]))
  constructor
  · rintro ⟨x,y,⟨a,c⟩,d,e⟩
    obtain ⟨x',h,k⟩ := hx.mp ⟨x,a,d⟩
    obtain ⟨y',h',k'⟩ := hy.mp ⟨y,c,e⟩
    exact ⟨(x',y'),⟨h,h'⟩,k,k'⟩
  · rintro ⟨⟨x,y⟩,⟨a,c⟩,d,e⟩
    obtain ⟨x',h,k⟩ := hx.mpr ⟨x,a,d⟩
    obtain ⟨y',h',k'⟩ := hy.mpr ⟨y,c,e⟩
    exact ⟨x',y',⟨h,h'⟩,k,k'⟩

def wall (b : Cell) : Wall :=
  if b.l = b.r then Wall.vertical (f.snap E b.l) (f.span E b.d b.u)
  else Wall.horizontal (f.snap E b.d) (f.span E b.l b.r)

theorem wall_box {b : Cell} (hb : b.flat) : (f.wall E b).box = f.window E b := by
  unfold wall
  split
  next h => rw [Wall.box,window,← h,span_single]
  next h => rw [Wall.box,window,← hb.resolve_left h,span_single]

theorem wall_hit {b : Cell} (hb : b.flat) {w : Window} (he : w.ends ⊆ E) :
    (∃ x y, (f.wall E b).on x y ∧ w.on x y) ↔
      ∃ z ∈ b.box, z ∈ (f.cell w).box := by
  simp only [← Wall.box_on,f.wall_box E hb]
  exact f.intersects E b he

theorem on_window {x y : ℚ} (hx : x ∈ E) (hy : y ∈ E) (b : Cell) :
    (f.window E b).on x y ↔ (f.map x,f.map y) ∈ b.box := by
  simp only [Window.on,window,Span.Has,span,le_max_iff,Cell.box,Set.mem_prod,Set.mem_Icc,
    (f.same E b.l x hx).1,(f.same E b.l x hx).2,(f.same E b.r x hx).1,
    (f.same E b.d y hy).1,(f.same E b.d y hy).2,(f.same E b.u y hy).1]
  rw [or_iff_right_of_imp (fun h => h.trans b.lr),or_iff_right_of_imp (fun h => h.trans b.du)]

end Axis
end
end SAP.Contact.Drawing
