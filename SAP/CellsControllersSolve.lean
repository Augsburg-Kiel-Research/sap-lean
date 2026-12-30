/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsControllersValid

@[expose] public section

/-!
# Solving the joint mixed sweep

The full-time entries contain a path of large controllers and the
small tasks chosen in its cell palettes. The local clearances certify
their union directly in the original address space.
-/
namespace SAP.Mixed.Controls
open Cells Finset Tiny
open Cells.Levels
open Quantitative.Cutoff (e η)

variable {ι K : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m) (C : Controls ι K)
    (hr : 2*C.radius ≤ X.capacity) (a : ℕ)
    [LinearOrder ι] [DecidableEq K] [Fintype ι]

abbrev Record (ι K : Type) (m : ℕ) := Entry ι (State K m) (Arc K m)

def rules := (C.profile X m).program T C.radius hr a

def finish (b : Record ι K m) : Answer ι :=
  combine (C.explicit b.steps) b.body.tasks b.body.addr

theorem finish_spec (b : Record ι K m)
    (h : Sound (C.sweep T) (C.rules T hr a) b)
    (ht : b.steps.map Prod.fst = List.finRange m) :
    X.Valid (C.finish b) ∧ X.value (C.finish b).tasks =
      (C.sweep T).pay b.steps + X.value b.body.tasks := by
  rw [C.pay_explicit T h.path ht]
  apply combine_valid (lo := b.body.addr) (w := X.height) (C.valid T h.path ht) h.body.valid
  intro i hi
  obtain ⟨l,hl,c,hp,hb,hu⟩ := h.body.has i hi
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hl
  have ha : X.height i ≤ C.radius := of_decide_eq_true hp.1
  refine ⟨i,⟨fun h' => ha.not_gt (C.large T h.path h'),?_⟩,le_rfl,le_rfl⟩
  intro j hj hm
  obtain ⟨t,hi',hj'⟩ := Levels.simultaneous T hm
  obtain ⟨x,hx,rfl⟩ := point ht t
  have hh := C.limits T h.path hj hx hj'
  let p := Profile.place C.radius a g c
  have he : trial.right p.2 ≤ C.free x.2 p.1 := of_decide_eq_true (hp.2.2 x hx hi')
  change Tiny.lo X.capacity p ≤ b.body.addr i at hb
  change _ ≤ Tiny.lo X.capacity p + Tiny.width p at hu
  rcases endpoints (C := X.capacity) p with ⟨hs,_,h₁⟩ | ⟨hs,h₁,_⟩
  · rw [hs] at he
    exact Or.inl (hu.trans (h₁.le.trans (he.trans hh.1)))
  · rw [hs] at he
    exact Or.inr (hh.2.trans ((sub_le_sub_left he _).trans (h₁.ge.trans hb)))

def records := (C.profile X m).table T C.radius hr a (C.sweep T)

def outputs := ((C.records T hr a).filter fun b =>
    decide (b.steps.map Prod.fst = List.finRange m)).map C.finish

def solve := X.best (C.outputs T hr a)

theorem table_spec : Table (C.sweep T) (C.rules T hr a) (C.records T hr a) η :=
  Profile.table_spec _ _ _ _ _ _ (C.bounded _ _) (C.fixed T)

theorem solve_valid : X.Valid (C.solve T hr a) := by
  apply X.best_valid
  intro b hb
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hm,ht⟩ := List.mem_filter.mp hv
  exact (C.finish_spec T hr a v ((C.table_spec T hr a).valid _ hm) (of_decide_eq_true ht)).1

theorem solve_score {p : ℤ → ι → ℚ} {s : State K m} {es : List (Arc K m)}
    (hw : (C.sweep T).walk s es) (ht : es.map Prod.fst = List.finRange m)
    (hc : Against (C.sweep T) p η es (C.rules T hr a)) :
    (C.sweep T).pay es + (1-11*η)*gain p (C.rules T hr a) (List.finRange m) ≤
      X.value (C.solve T hr a).tasks := by
  have hi := C.table_spec T hr a
  by_cases hn : es = []
  · subst es
    rw [← ht,List.map_nil,gain_nil]
    simpa [SlotGraph.pay] using X.value_nonneg (C.solve T hr a).tasks
  have hd : es.map (C.sweep T).time <:+: List.finRange m := by
    change es.map Prod.fst <:+: _
    rw [ht]
  have hrk : Ranks (C.rules T hr a) es := Profile.ranked _ _ _ _ _ (fun x _ => C.scalar_mem x.2)
  obtain ⟨j,⟨_,he,_⟩,hs⟩ := hi.best s es hn hw hd hrk p hc
  let b := (C.records T hr a).get j
  have hb : b ∈ C.records T hr a := List.get_mem _ _
  have ht' : b.steps.map Prod.fst = List.finRange m := he.trans ht
  have hm : C.finish b ∈ C.outputs T hr a :=
    List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true ht'⟩,rfl⟩
  apply le_trans _ (X.le_best hm)
  rw [(C.finish_spec T hr a b (hi.valid _ hb) ht').2,← ht]
  exact hs

end SAP.Mixed.Controls
