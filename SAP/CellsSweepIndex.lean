/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepTour

@[expose] public section

/-! Conversion between the tile chain and the optimizer's indexed paths preserves dates, profits and per-slot permissions. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [DecidableEq ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}

variable {E es : List (Step ι m)} {e : Step ι m}


namespace Book
variable (C : Book ι (Parcel ι) m)

def steps (is : List C.Index) := is.map C.tiles.get

omit [DecidableEq ι] in
theorem toTour {is : List C.Index} (h : C.sequence p is) : Tour C.tiles p C.goal (C.steps is) := by
  induction is generalizing p with
  | nil => rw [show p = C.goal from h]; exact Tour.nil _
  | cons i is ih =>
    rw [sequence] at h
    rw [← h.1]
    exact .cons (C.tiles.get_mem i) (ih h.2.2)

theorem fromTour (hok : ∀ e ∈ C.tiles, StepOK D x y g e)
    (h : Tour C.tiles p b es) (hb : b = C.goal) :
    ∃ is, C.sequence p is ∧ C.steps is = es := by
  induction h with
  | nil => exact ⟨[],hb,rfl⟩
  | @cons e b es he _ ih =>
    obtain ⟨is,hi,he'⟩ := ih hb
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
    have hh := hok _ he
    have hm := (hh.valid.cart.panel hh.positive).range.2
    have hlt := hh.positive
    refine ⟨i::is,⟨rfl,?_,hi⟩,by rw [steps,List.map_cons,←steps,he']⟩
    rw [hh.time]
    exact dates_nonempty (by omega) hlt

theorem prices (hok : ∀ e ∈ C.tiles, StepOK D x y g e)
    {is : List C.Index} (h : C.Path is) : (bundle (C.steps is)).credit = C.charge is := by
  rw [bundle_credit hok (C.toTour h.sequence),steps,List.map_map]
  rfl

end Book

def catalog (D : Job X m) (g : ℤ) (p b : Vertex ι) (E : List (Step ι m)) :
    Book ι (Parcel ι) m :=
  ⟨D.side,D.M.query,D.R,D.a,g,startTime p,startTime b-1,p,b,E⟩

namespace Tour
variable (hok : ∀ e ∈ E, StepOK D x y g e)
include hok

theorem path (h : Tour E p b es) (hl : startTime p < startTime b) :
    let C := catalog D g p b E
    ∃ is, C.Path is ∧ C.steps is = es := by
  intro C
  obtain ⟨is,hi,he⟩ := C.fromTour hok h rfl
  refine ⟨is,⟨hi,?_⟩,he⟩
  have hh : C.timeline is = (C.steps is).flatMap Tile.dates := by
    rw [Book.steps,List.flatMap_map]; rfl
  rw [hh,he,h.time hok]
  unfold Book.ts
  change _ = (List.finRange m).filter fun t =>
    decide (startTime p ≤ t.val ∧ t.val ≤ startTime b-1)
  unfold dates
  congr 1
  funext t
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem represented (h : Tour E p b es) (hl : startTime p < startTime b)
    (hs : Sample D.T D.R D.M L w) (ha : L.a = D.side)
    (hp : p.1 = L.gate D.T D.R w (cutoff D.a g) (startTime p))
    (hb : b.1 = L.gate D.T D.R w (cutoff D.a g) (startTime b))
    (hh : L.High D.T D.R (startTime p) (startTime b-1) (level D.a g))
    (hr : ∀ e ∈ es, Emits D g L e) :
    let C := catalog D g p b E
    ∀ is, C.steps is = es → C.Represents D.T L is := by
  intro C is he
  refine ⟨hs.physical,hs.separate,hs.listed.tests.symm,ha.symm,hh,?_,?_⟩
  · have hm := ((h.row hok).cart.panel hl).range
    change (decode D.T (startTime p) (startTime b-1) D.a g p.1 b.1).Sound ..
    rw [hp,hb]
    have hc := correct hh hs.witnesses hm.1 hm.2
    unfold record at hc
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ startTime b)] at hc
  intro i hi
  exact h.frames hok hr _ (he ▸ (show C.tiles.get i ∈ C.steps is from List.mem_map_of_mem hi))

end Tour

end Scene
end SAP.Quantitative.Saturation
