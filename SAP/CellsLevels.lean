/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsChainsOutput

@[expose] public section

/-!
# Ordered families of cell palettes

The same explicit sweep is used at every level. The cells, choice of
ordinary slots, and the two lifetime tests change with the level.
An interval table is indexed by the slots in the interval and a pair
of prescribed boundary vertices.
-/
namespace SAP.Cells.Levels
open Quantitative.Path.Sweep

abbrev Sweep (ι σ E : Type) (m : ℕ) := SlotGraph ι σ E m 0 0

variable {ι σ E : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)

structure Level (T : Schedule X m) (E : Type) where
  number : ℤ
  k : ℕ
  lo : Fin k → ℚ
  width : Fin k → ℚ
  good : (Board.mk T [] (fun _ _ => false) lo width).Bounds
  keep : E → Bool
  allow : ι → Fin k → Bool
  offer : E → Fin k → Bool
  test : E → Fin 2 → Bool

variable {T} (P : Sweep ι σ E m) (L : Level T E) (ls : List (Level T E))

def Level.board : Board X m L.k := Board.mk T [] (fun _ _ => false) L.lo L.width

def Level.program [DecidableEq σ] (s t : σ) : SlotGraph ι σ E m L.k 2 where
  start := s
  accepts a := decide (a = t)
  vertices := P.vertices
  covered := P.covered
  edges := P.edges
  time := P.time
  timestamp := P.timestamp
  dst := P.dst
  allow := L.allow
  offer := L.offer
  witness := L.test
  reward := P.reward

def Level.Permits (i : ι) (c : Fin L.k) (es : List E) :=
  L.allow i c ∧
  (∀ j, ∃ e ∈ es, L.test e j ∧ Here T i (P.time e).val) ∧
  ∀ e ∈ es, Here T i (P.time e).val → L.offer e c

def Level.Has (es : List E) (i : ι) (y : ℚ) :=
  ∃ c : Fin L.k, L.Permits P i c es ∧ L.lo c ≤ y ∧ y + X.height i ≤ L.lo c + L.width c

def Level.view (e : E) := (P.time e,L.offer e,L.test e)

def Level.Equiv (xs ys : List E) := xs.map (L.view P) = ys.map (L.view P)

def Ranks (es : List E) := ∀ e ∈ es, ∃ l ∈ ls, l.keep e

def Stable := ∀ (s : σ) (xs ys : List E),
    P.walk s xs → P.walk s ys → P.finish s xs = P.finish s ys →
    xs.map P.time <:+: List.finRange m → xs.map P.time = ys.map P.time →
    Ranks ls xs → Ranks ls ys → L.Equiv P xs ys

def Compatible := ∀ u ∈ ls,
    (∀ c d, L.lo c + L.width c ≤ u.lo d ∨ u.lo d + u.width d ≤ L.lo c) ∧
    ∀ es i c d, L.Permits P i c es → ¬ u.Permits P i d es

inductive Coherent : List (Level T E) → Prop
  | nil : Coherent []
  | cons {l us} : Stable P l us → Compatible P l us → Coherent us → Coherent (l::us)

structure Body (es : List E) (a : Answer ι) : Prop where
  valid : X.Valid a
  inside : ∀ i ∈ a.tasks, Window.Inside T (es.map P.time) i
  has : ∀ i ∈ a.tasks, ∃ l ∈ ls, l.Has P es i (a.addr i)

structure Entry (ι σ E : Type) where
  enter : σ
  steps : List E
  body : Answer ι

def Entry.row (X : Instance ι) (b : Entry ι σ E) : Chains.Row σ E :=
  ⟨b.enter,b.steps,X.value b.body.tasks⟩

structure Sound (a : Entry ι σ E) : Prop where
  dates : a.steps.map P.time <:+: List.finRange m
  path : P.walk a.enter a.steps
  ranks : Ranks ls a.steps
  body : Body P ls a.steps a.body

def Matches (s t : σ) (ts : List (Fin m)) (a : Entry ι σ E) :=
  a.enter = s ∧ a.steps.map P.time = ts ∧ P.finish s a.steps = t

theorem Level.Equiv.permits {xs ys : List E} (h : L.Equiv P xs ys) (i : ι) (c : Fin L.k)
    (hx : L.Permits P i c xs) : L.Permits P i c ys := by
  refine ⟨hx.1,?_,?_⟩
  · intro j
    obtain ⟨e,he,ht,hr⟩ := hx.2.1 j
    have hm : L.view P e ∈ ys.map (L.view P) := h ▸ List.mem_map.mpr ⟨e,he,rfl⟩
    obtain ⟨f,hf,heq⟩ := List.mem_map.mp hm
    obtain ⟨htm,_,hts⟩ := Prod.mk.inj heq |>.imp_right Prod.mk.inj
    exact ⟨f,hf,hts.symm ▸ ht,by rwa [htm]⟩
  · intro e he hr
    have hm : L.view P e ∈ xs.map (L.view P) := Eq.mpr
      (congrArg (L.view P e ∈ ·) h) (List.mem_map.mpr ⟨e,he,rfl⟩)
    obtain ⟨f,hf,heq⟩ := List.mem_map.mp hm
    obtain ⟨htm,hof,_⟩ := Prod.mk.inj heq |>.imp_right Prod.mk.inj
    rw [← hof]
    exact hx.2.2 _ hf (by rwa [htm])

theorem program_finish [DecidableEq σ] (s t u : σ) (es : List E) :
    (L.program P s t).finish u es = P.finish u es := by
  induction es generalizing u with
  | nil => rfl
  | cons e es ih => exact ih _

theorem program_walk [DecidableEq σ] (s t u : σ) (es : List E) :
    (L.program P s t).walk u es ↔ P.walk u es := by
  induction es generalizing u with
  | nil => rfl
  | cons e es ih => exact and_congr_right (fun _ => ih _)

theorem program_chain [DecidableEq σ] (s t : σ) (es : List E) :
    (L.program P s t).Chain s es ↔ P.walk s es ∧ P.finish s es = t := by
  rw [SlotGraph.Chain,program_finish,program_walk]
  exact and_congr_right (fun _ => Iff.of_eq decide_eq_true_eq)

end SAP.Cells.Levels
