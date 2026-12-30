/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepSchedule

@[expose] public section

/-! The ordered tile chain stitches into one stored answer. Status at the right cut of each tile controls the first slot of its successor. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [DecidableEq ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}

variable {E es : List (Step ι m)} {e : Step ι m}


inductive Tour (E : List (Step ι m)) : Vertex ι → Vertex ι → List (Step ι m) → Prop
  | nil (p : Vertex ι) : Tour E p p []
  | cons {e : Step ι m} {b : Vertex ι} {es : List (Step ι m)} : e ∈ E → Tour E e.dst b es → Tour E e.src b (e::es)

def bundle : List (Step ι m) → Parcel ι
  | [] => Parcel.empty ι
  | e::es => e.saved.join (startTime e.dst) (bundle es)

theorem bundle_credit (hok : ∀ e ∈ E, StepOK D x y g e) (h : Tour E p b es) :
    (bundle es).credit = (es.map Tile.credit).sum := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
    rw [bundle,List.map_cons,List.sum_cons,(hok _ he).fee,←ih]
    rfl

namespace Tour
variable (hok : ∀ e ∈ E, StepOK D x y g e)
include hok

theorem row (h : Tour E p b es) : GoodRow D x y (g+1) p b (bundle es) := by
  induction h with
  | nil => exact GoodRow.empty
  | cons he _ ih => exact (hok _ he).valid.join ih

theorem time (h : Tour E p b es) : es.flatMap Tile.dates = dates m (startTime p) (startTime b) := by
  induction h with
  | nil => exact (dates_empty _ _).symm
  | cons he ht ih =>
    rw [List.flatMap_cons,ih,(hok _ he).time]
    exact dates_append _ (hok _ he).positive.le (ht.row hok).cart.le

theorem reports (h : Tour E p b es) (hx : x = cutoff D.a g)
    (hf : FitsRow D x (startTime p) (startTime b) (bundle es) L w) :
    ∀ e ∈ es, Emits D g L e := by
  induction h with
  | nil => simp
  | cons he ht ih =>
    intro e he'
    rcases List.mem_cons.mp he' with rfl|he'
    · exact (hok _ he).reports hx _ _ ((hok _ he).valid.left (ht.row hok) hf)
    exact ih ((hok _ he).valid.right (ht.row hok) hf) e he'

omit hok in
theorem first (h : Tour E p b es) (hl : startTime p < startTime b)
    (hr : ∀ e ∈ es, Emits D g L e) (hp : running p) :
    L.Ordinary D.T D.R (level D.a (g+1)) (startTime p) := by
  cases h with
  | nil => exact False.elim (lt_irrefl _ hl)
  | cons _ _ => exact (hr _ List.mem_cons_self).1 hp

theorem frames (h : Tour E p b es) (hr : ∀ e ∈ es, Emits D g L e) :
    ∀ e ∈ es, ∀ t ∈ e.dates, (e.info t).Good D.T L D.a g t.val ∧
      L.Next D.T D.R (startTime b-1) D.a g t.val e.higher := by
  induction h with
  | nil => simp
  | cons he ht ih =>
    have hr' := fun z hz => hr z (List.mem_cons_of_mem _ hz)
    intro z hz t hh
    rcases List.mem_cons.mp hz with rfl|hz
    · have h' := (hr _ List.mem_cons_self).2 _ hh
      have hh' := hh
      rw [(hok _ he).time] at hh'
      have hl := (dates_mem.mp hh').2
      have hu := (ht.row hok).cart.le
      exact ⟨h'.1,h'.2 _ (by omega) (by omega) fun hb hs => ht.first (by omega) hr' hb⟩
    exact ih hr' _ hz _ hh

end Tour

end Scene
end SAP.Quantitative.Saturation
