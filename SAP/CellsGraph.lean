/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsFixedPath

@[expose] public section

/-!
# Layered cell decisions

Each decision layer processes one task. An arc charges the loss relative
to a best continuation. Its limit is the first unavailable slot in the
part of the path it traverses, or m if all slots are available. An old
assignment can traverse this arc exactly when its last slot precedes the
limit. The allowed field controls new assignments.
-/

namespace SAP.Cells
open Game Planner Trace Finset

structure Graph (ι σ E : Type) (k : ℕ) where
  start : σ
  vertices : List σ
  covered : ∀ s, s ∈ vertices
  edges : ι → σ → List E
  dst : E → σ
  limit : E → Fin k → ℕ
  allowed : E → Fin k → Bool
  loss : E → ℚ
  nonneg : ∀ e, 0 ≤ loss e

namespace Graph
open Fixed.Config

variable {ι σ E : Type} {I : Instance ι} {m k : ℕ}
    (C : Fixed.Config I m k) (G : Graph ι σ E k)

abbrev State (C : Fixed.Config I m k) (σ : Type) :=
  Option (σ × RecordState.State C.n m k)

abbrev W (ι E : Type) (k : ℕ) := List E × History ι k
abbrev Move (C : Fixed.Config I m k) (σ E : Type) :=
  Action (State C σ) (Fin k × ι) (W ι E k)

def states : List (State C σ) := none :: G.vertices.flatMap fun s =>
    (RecordState.states C.n m k).map fun q => some (s,q)

theorem states_cover (s : State C σ) : s ∈ states C G := by
  cases s with
  | none => exact List.mem_cons_self
  | some p =>
    obtain ⟨v,q⟩ := p
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v,G.covered v,
      List.mem_map.mpr ⟨q,RecordState.covered _,rfl⟩⟩)

theorem states_length : (states C G).length =
    G.vertices.length * (2^(2*C.n+1)*(m+1))^k + 1 := by
  simp only [states,List.length_cons,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat,RecordState.length_states]

def startState : State C σ := C.initial.map fun q => (G.start,q)

def terminal (C : Fixed.Config I m k) : State C σ → ℚ
  | none => -C.U
  | some _ => 0

def lossOf (es : List E) := (es.map G.loss).sum

def clear (q : Fin k → RecordState) (e : E) :=
  decide (∀ c, (q c).stop ≤ G.limit e c)

def skip (q : RecordState.State C.n m k) (e : E) : Move C σ E :=
  fixed (-G.loss e) (some (G.dst e,q)) (fun w => (e::w.1,w.2))

def stop (C : Fixed.Config I m k) : Move C σ E := fixed 0 none id

def takeNext (q : Fin k → RecordState) (e : E) (i : ι) (c : Fin k) (b : Bool) :=
  (C.next q i c b).map fun r => (G.dst e,r)

variable [Fintype ι] [DecidableEq ι]

def take (q : Fin k → RecordState) (e : E) (i : ι) (c : Fin k) : Move C σ E :=
  ⟨I.profit i - G.loss e,C.z i c,active (I := I) i c,takeNext C G q e i c,
    fun _ w => (e::w.1,(i,c)::w.2)⟩

def actions (q : RecordState.State C.n m k) (i : ι) (v : σ) : List (Move C σ E) :=
  ((G.edges i v).filter (G.clear q.val)).flatMap fun e =>
    skip C G q e :: ((List.finRange k).filter (fun c => G.allowed e c && C.allowed i c)).map
      (take C G q.val e i)

def stage (i : ι) : Stage (State C σ) (Fin k × ι) (W ι E k)
  | none => .one (stop C)
  | some (v,q) => options (stop C) (actions C G q i v)

def stages (xs : List ι) := xs.map (stage C G)

def tree (xs : List ι) := game (terminal C) (stages C G xs)

def accessible (h : History ι k) (e : E) :=
  ∀ p ∈ h, C.T.last p.1 < G.limit e p.2

inductive Prefix : List ι → σ → W ι E k → Prop where
  | beginPath : Prefix [] G.start ([],[])
  | skip {xs v es h i e} (old : Prefix xs v (es,h)) (edge : e ∈ G.edges i v)
      (free : accessible C G h e) :
      Prefix (i::xs) (G.dst e) (e::es,h)
  | take {xs v es h i e c} (old : Prefix xs v (es,h)) (edge : e ∈ G.edges i v)
      (free : accessible C G h e) (yes : G.allowed e c = true) :
      Prefix (i::xs) (G.dst e) (e::es,(i,c)::h)

def Recorded (q : Fin k → RecordState) (h : History ι k) :=
  ∀ c u, (q c).stop ≤ u ↔ ∀ p ∈ h, p.2 = c → C.T.last p.1 < u

omit [Fintype ι] [DecidableEq ι] in
theorem clear_iff {q : Fin k → RecordState} {h : History ι k}
    (hr : Recorded C q h) (e : E) :
    G.clear q e = true ↔ accessible C G h e := by
  rw [clear,decide_eq_true_eq]
  constructor
  · exact fun hz p hp => (hr p.2 _).mp (hz p.2) p hp rfl
  · exact fun ht c => (hr c _).mpr fun p hp he => he ▸ ht p hp

omit [Fintype ι] [DecidableEq ι] in
theorem record_step {q : Fin k → RecordState} {h : History ι k}
    (hr : Recorded C q h) (i : ι) (c : Fin k) (b : Bool) :
    Recorded C (Trace.advance C.d q (C.arrival i c b)) ((i,c)::h) := by
  intro j u
  by_cases h : j = c
  · subst j
    simp [Trace.advance,arrival,RecordState.accept,RecordState.expire,max_le_iff,
      hr _ _,and_comm]
  · simp [Trace.advance,arrival,RecordState.expire,h,Ne.symm h,hr _ _]

end Graph
end SAP.Cells
