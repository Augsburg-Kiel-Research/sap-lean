/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneBudget
public import SAP.RuntimeSceneDepth

@[expose] public section

/-! # A common polynomial budget for every component entering a table row -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


namespace Source
variable (D : Source) {m : ℕ} (J : Scene.Job D.X m) (g : ℤ)

def areaBound (r : Scene.Region D.Label) (b : ℕ) :=
  bits (D.region r) ≤ b ∧
  bits (pack D.actor (carry D.X (Scene.cutoff J.a (g+1)) r.P r.B)) ≤ b ∧
  bits (D.answer (J.seed r.l r.v)) ≤ b ∧
  ∀ t < m, bits (D.view (Scene.emptyFrame J r.l r.v r.P r.B t)) ≤ b

def scaleBound (b : ℕ) :=
  (J.regions (Scene.cutoff J.a g)).length ≤ b ∧
  (∀ r ∈ J.regions (Scene.cutoff J.a g), D.areaBound J g r b) ∧
  (∀ (p q : Scene.Vertex D.Label) (E : List (Scene.Step D.Label m))
    (y : Scene.Book.Pick (catalog J g p q E)), y ∈ (catalog J g p q E).select J.T J.hc →
    ∀ i, bits (y.placed.addr i) ≤ b)

def commonBound (b : ℕ) :=
  bits (0:ℚ) ≤ b ∧
  (∀ t < m, bits (D.view ((Parcel.empty D.Label).frame t)) ≤ b) ∧
  (∀ f ∈ J.frameList maxActors, bits (D.view f) ≤ b) ∧
  (∀ g ∈ sweepRanks J, D.scaleBound J g b)

end Source
variable {g : Ω → ℤ} {r : ∀ x, Scene.Region (D x).Label}

theorem HasScene.areaBudget (h : HasScene e D J) (hg : Runs e g) (hr : HasArea e D r) :
    Budget e (fun x => (D x).areaBound (J x) (g x) (r x)) := by
  refine hr.budget.and ?_
  refine (hr.P.carry hr.B (h.shift.cutoff (hg.addZ (.const 1)))).budget.and ?_
  refine (h.seed id (Runs.input _) hr.l hr.v).budget.and ?_
  have hw := h.blanks hr.P hr.B hr.l hr.v
  refine hw.budget.imp ?_
  intro x b hb t ht
  apply le_trans _ hb
  apply bits_mem
  exact List.mem_ofFn.mpr ⟨⟨t,ht⟩,rfl⟩

theorem HasScene.scaleBudget (h : HasScene e D J) (hi : HasJobs e D (fun x => (J x).T.ids)) (hg : Runs e g) :
    Budget e (fun x => (D x).scaleBound (J x) (g x)) := by
  have hr := h.regions (h.shift.cutoff hg)
  refine (Scan.count hr).limit.and ?_
  refine Budget.and (hr.budgetAll _ (h.capture.areaBudget hg.capture (Runs.item _ _ _))) ?_
  have hs : HasSchedule e D (fun x => (J x).T) := ⟨h.data,h.times,hi,h.first,h.last⟩
  have hp := h.radius.scenePalette h.shift hg
  let B := fun x => Palette.board (J x).T (J x).R (J x).a (g x)
  let c := read (fun x => List.finRange (Palette.palette (J x).R (J x).a (g x)).card)
    e (fun _ i => i.val)
  have hc : HasScenePalette c (fun u => (J u.w).R) (fun u => (J u.w).a)
      (fun u => g u.w) := hp.capture
  have ht := hc.get (c := fun u : Cursor (fun x => List.finRange
    (Palette.palette (J x).R (J x).a (g x)).card) => u.item) (Runs.item _ _ _)
  have hy := hp.count.columns (fun x t => ((B x).lo t,(B x).width t))
    ((ht.lo h.data.capacity.capture).pair ht.width)
  obtain ⟨c',d',hfill⟩ := fill_rate
  refine (hs.expanded.boxBound accuracy hy.length c' d').limit.imp ?_
  intro x b hb p q E y hy i
  apply le_trans _ hb
  apply (D x).pick_bound hfill (J x).T (catalog (J x) (g x) p q E) (J x).hc _ hy i
  intro t
  exact bits_mem (List.mem_ofFn.mpr ⟨t,rfl⟩)

theorem HasScene.commonBudget (h : HasScene e D J) (hi : HasJobs e D (fun x => (J x).T.ids)) :
    Budget e (fun x => (D x).commonBound (J x)) := by
  refine (Runs.const (0:ℚ)).budget.and ?_
  refine Budget.and ?_ ?_
  · have hm := h.times.columns (fun x (t : Fin (m x)) =>
      (D x).view ((Parcel.empty (D x).Label).frame t.val)) (by
        have h₁ := HasSet.empty (a := fun x => (D x).mark) (e := e)
        have h₂ := HasSet.empty (a := fun x => (D x).actor) (e := e)
        have ho := Runs.const (e := e) (meterKey none)
        exact (Runs.item _ _ _).pair (ho.capture.pair (ho.capture.pair (ho.capture.pair
          ((Runs.const (0:ℚ)).pair (h₁.capture.pair h₂.capture))))))
    refine hm.budget.imp ?_
    intro x b hb t ht
    exact (bits_mem (List.mem_ofFn.mpr ⟨⟨t,ht⟩,rfl⟩)).trans hb
  refine Budget.and ?_ ?_
  · refine (h.frameList maxActors).budget.imp ?_
    intro x b hb f hf
    exact (bits_mem (List.mem_map_of_mem hf)).trans hb
  apply h.sweepRanks.records.budgetAll
  exact h.capture.scaleBudget hi.capture Runs.slot

end SAP.Runtime
