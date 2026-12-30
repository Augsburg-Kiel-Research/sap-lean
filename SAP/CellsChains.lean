/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsWalk

@[expose] public section

/-!
# Replacing higher runs by private chains

A table row contains a fixed nonempty path and an extra profit.
Its first edge receives the extra profit. Interior states must follow
the prescribed path, and equal remaining suffixes may share a state.
No outgoing transition can skip part of a chosen path.
-/
namespace SAP.Cells.Chains

structure Row (σ E : Type) where
  enter : σ
  steps : List E
  credit : ℚ

variable {ι σ E : Type} {m k q r : ℕ} (P : SlotGraph ι σ E m k q)
    (keep : E → Bool) (R : Fin r → Row σ E)

def pool := (List.finRange r).flatMap fun a => (R a).steps.tails

theorem mem_pool (a : Fin r) : (R a).steps ∈ pool R :=
  List.mem_flatMap.mpr ⟨a,List.mem_finRange a,(List.mem_tails _ _).mpr List.suffix_rfl⟩

theorem mem_tail (e : E) (es : List E) (h : e::es ∈ pool R) : es ∈ pool R := by
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨a,ha,(List.mem_tails _ _).mpr
    ((List.suffix_cons e _).trans ((List.mem_tails _ _).mp hs))⟩

abbrev State := σ ⊕ {es : List E // es ∈ pool R}
abbrev Ticket (E : Type) (r : ℕ) := E × List E × Option (Fin r)

def issue (e : E) : Ticket E r := (e,[],none)

def continuing : {es : List E // es ∈ pool R} → List (Ticket E r)
  | ⟨[],_⟩ => []
  | ⟨e::es,_⟩ => [(e,es,none)]

def emit : List E → Option (Fin r) → List (Ticket E r)
  | [],_ => []
  | e::es,a => (e,es,a)::emit es none

def original (es : List (Ticket E r)) := es.map Prod.fst

def chosen (es : List (Ticket E r)) := es.filterMap (fun a => a.2.2)

def credit (as : List (Fin r)) := (as.map fun a => (R a).credit).sum

theorem original_emit (es : List E) (a : Option (Fin r)) : original (emit es a) = es := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => exact congrArg (List.cons e) (ih none)

theorem chosen_emit (es : List E) (a : Option (Fin r)) (h : es ≠ []) :
    chosen (emit es a) = a.toList := by
  induction es generalizing a with
  | nil => contradiction
  | cons e es ih =>
    have he : chosen (emit es (none : Option (Fin r))) = [] := by
      by_cases hs : es = []
      · rw [hs]; rfl
      · exact ih none hs
    cases a <;> simp [emit,chosen] at he ⊢ <;> exact he

variable [DecidableEq σ] [DecidableEq E]

def next (e : E) (es : List E) : State R :=
  if h : es ≠ [] ∧ es ∈ pool R then Sum.inr ⟨es,h.2⟩ else Sum.inl (P.dst e)

def initial (s : σ) (a : Fin r) : Option (Ticket E r) :=
  if s = (R a).enter then (emit (R a).steps (some a)).head? else none

def choices (t : Fin m) : State R → List (Ticket E r)
  | .inl s => ((P.edges t s).filter keep).map issue ++
    (List.finRange r).filterMap (initial R s)
  | .inr u => continuing R u

def graph : SlotGraph ι (State R) (Ticket E r) m k q where
  start := Sum.inl P.start
  accepts := Sum.elim P.accepts (fun _ => false)
  vertices := P.vertices.map Sum.inl ++ (pool R).attach.map Sum.inr
  covered s := by
    cases s with
    | inl s => exact List.mem_append_left _ (List.mem_map.mpr ⟨s,P.covered _,rfl⟩)
    | inr u => exact List.mem_append_right _ (List.mem_map.mpr ⟨u,List.mem_attach _ _,rfl⟩)
  edges t s := (choices P keep R t s).filter fun a => decide (P.time a.1 = t)
  time a := P.time a.1
  timestamp _ _ _ h := of_decide_eq_true (List.mem_filter.mp h).2
  dst a := next P R a.1 a.2.1
  allow := P.allow
  offer a := P.offer a.1
  witness a := P.witness a.1
  reward a := P.reward a.1 + a.2.2.elim 0 (fun j => (R j).credit)

theorem chain_cons (s : State R) (a : Ticket E r) (as : List (Ticket E r)) :
    (graph P keep R).Chain s (a::as) ↔ a ∈ choices P keep R (P.time a.1) s ∧
      (graph P keep R).Chain (next P R a.1 a.2.1) as := by
  rw [SlotGraph.chain_cons]
  simp [graph]

theorem mandatory (e : E) (es : List E) (h : e::es ∈ pool R)
    (as : List (Ticket E r)) :
    (graph P keep R).Chain (Sum.inr ⟨e::es,h⟩) as ↔
      ∃ ys, as = (e,es,none)::ys ∧ (graph P keep R).Chain (next P R e es) ys := by
  cases as with
  | nil => simp [SlotGraph.chain_nil,graph]
  | cons a as =>
    rw [chain_cons,choices,continuing,List.mem_singleton]
    simp only [List.cons.injEq]
    constructor
    · rintro ⟨rfl,h⟩; exact ⟨_,⟨rfl,rfl⟩,h⟩
    · rintro ⟨ys,⟨rfl,rfl⟩,h⟩; exact ⟨rfl,h⟩

theorem suffix (e : E) (es : List E) (he : es ∈ pool R) (as : List (Ticket E r)) :
    (graph P keep R).Chain (next P R e es) as ↔
      ∃ ys, as = emit es none ++ ys ∧
        (graph P keep R).Chain (Sum.inl (P.finish (P.dst e) es)) ys := by
  induction es generalizing e as with
  | nil => simp [next,emit,SlotGraph.finish]
  | cons f es ih =>
    have hn : next P R e (f::es) = Sum.inr ⟨f::es,he⟩ := by simp [next,he]
    rw [hn,mandatory,emit]
    constructor
    · rintro ⟨ys,rfl,h⟩
      obtain ⟨zs,rfl,hr⟩ := (ih f (mem_tail R f es he) ys).mp h
      exact ⟨zs,rfl,hr⟩
    · rintro ⟨zs,rfl,hr⟩
      exact ⟨_,rfl,(ih f (mem_tail R f es he) _).mpr ⟨zs,rfl,hr⟩⟩

theorem permit {X : Instance ι} (T : Schedule X m) (i : ι) (c : Fin k)
    (as : List (Ticket E r)) :
    (graph P keep R).Permits T i c as ↔ P.Permits T i c (original as) := by
  unfold SlotGraph.Permits original
  simp [graph]

theorem pay (as : List (Ticket E r)) :
    (graph P keep R).pay as = P.pay (original as) + credit R (chosen as) := by
  induction as with
  | nil => simp [SlotGraph.pay,original,credit,chosen]
  | cons a as ih =>
    obtain ⟨e,es,_|j⟩ := a <;>
      simp [SlotGraph.pay,original,credit,chosen,graph] at ih ⊢ <;> rw [ih] <;> ring

end SAP.Cells.Chains
