/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsChainsWalk
public import SAP.CellsWindow

@[expose] public section

/-!
# The local table entry

Optimize all interleavings of explicit edges and prescribed paths on
any time range. The path solver collects each prescribed path's extra
credit just once while testing current assignments at every interior
slot. A row is identified by its index even when several rows share
a suffix or have equal total profit.
-/
namespace SAP.Cells.Chains
open Network

variable {ι σ E : Type} {X : Instance ι} {m k q r : ℕ} (P : SlotGraph ι σ E m k q)
    (keep : E → Bool) (R : Fin r → Row σ E) (A : Board X m k) (ts : List (Fin m))

structure Result (ι E : Type) (k r : ℕ) extends Solution ι E k where
  rows : List (Fin r)

def result (a : Solution ι (Window.Arc (State R) (Ticket E r) m) k) : Result ι E k r :=
  ⟨⟨original (Window.read a.route),a.cell,a.addr⟩,chosen (Window.read a.route)⟩

variable [LinearOrder ι] [Fintype ι] [DecidableEq σ] [DecidableEq E]

structure Valid (b : Result ι E k r) : Prop where
  time : b.route.map P.time = ts
  chain : Decomp P keep R P.start b.route b.rows
  allow : ∀ i c, b.cell i = some c → Window.Inside A.T ts i ∧ P.Permits A.T i c b.route
  fits : X.Fits (assigned b.cell) (fun i => (b.addr i:ℝ))
  bounds : ∀ i c, b.cell i = some c →
    A.lo c ≤ b.addr i ∧ b.addr i + X.height i ≤ A.lo c + A.width c

def localGraph := Window.graph A.T (graph P keep R) ts

omit [LinearOrder ι] in
theorem project_spec (ht : ts.Sublist (List.finRange m))
    {a : Solution ι (Window.Arc (State R) (Ticket E r) m) k}
    (h : (localGraph P keep R A ts).Valid A a) :
    Valid P keep R A ts (result R a) := by
  have hr := Window.decode A.T (graph P keep R) ts h.route
  rw [Window.dates _ ht,SlotGraph.route_iff] at hr
  refine ⟨?_,decode P keep R _ hr.2,?_,h.fits,h.bounds⟩
  · rw [result,original,List.map_map]
    exact hr.1
  · intro i c hi
    have hh := (Window.permit A.T (graph P keep R) ts i c a.route).mp (h.allow _ _ hi)
    exact ⟨hh.1,(permit P keep R A.T _ _ _).mp hh.2⟩

def solve (hb : A.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    Option (Result ι E k r) :=
  ((localGraph P keep R A ts).solve A hb η hη h1).map (result R)

theorem solve_spec (ht : ts.Sublist (List.finRange m))
    (hb : A.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    (∀ b ∈ solve P keep R A ts hb η hη h1, Valid P keep R A ts b) ∧
    ∀ es js, es.map P.time = ts → Decomp P keep R P.start es js →
      ∀ x, Fractional X A.width η x →
      (∀ i c, 0 < x i c → Window.Inside A.T ts i ∧ P.Permits A.T i c es) →
      ∃ b ∈ solve P keep R A ts hb η hη h1,
        P.pay es + credit R js + (1-11*η)*fractionalValue X x ≤
          P.pay b.route + credit R b.rows + X.value (assigned b.cell) := by
  obtain ⟨hv,hs⟩ := (localGraph P keep R A ts).solve_spec A hb η hη h1
  constructor
  · intro b hb'
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb'
    exact project_spec P keep R A ts ht (hv _ ha)
  · intro es js he hd x F hp
    obtain ⟨ys,hy,rfl,rfl⟩ := encode P keep R hd
    have hr : (graph P keep R).Route ((List.finRange m).filter fun t => decide (t ∈ ts))
        (graph P keep R).start ys := by
      rw [Window.dates _ ht,SlotGraph.route_iff]
      rw [original,List.map_map] at he
      exact ⟨he,hy⟩
    obtain ⟨zs,hz,hzy⟩ := Window.encode A.T (graph P keep R) ts hr
    obtain ⟨a,ha,hh⟩ := hs zs hz x F (by
      intro i c hi
      have hm := hp i c hi
      apply (Window.permit A.T (graph P keep R) ts i c zs).mpr
      rw [hzy,permit]
      exact hm)
    rw [localGraph,Window.pay,Window.pay,hzy,pay,pay] at hh
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨a,ha,rfl⟩,hh⟩

omit [DecidableEq E] [DecidableEq σ] [LinearOrder ι] [Fintype ι] in
theorem pool_size (hr : ∀ j, (R j).steps.length ≤ m) : (pool R).length ≤ r*(m+1) := by
  have hh (js : List (Fin r)) :
      (js.flatMap fun j => (R j).steps.tails).length ≤ js.length*(m+1) := by
    induction js with
    | nil => simp
    | cons j js ih =>
      rw [List.flatMap_cons,List.length_append,List.length_tails,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (Nat.succ_le_succ (hr j)) ih).trans_eq (Nat.add_comm _ _)
  simpa [pool] using hh (List.finRange r)

omit [LinearOrder ι] [Fintype ι] in
theorem sizes (hr : ∀ j, (R j).steps.length ≤ m) (d : ℕ) (hd : ∀ t s, (P.edges t s).length ≤ d) :
    (localGraph P keep R A ts).vertices.length ≤ P.vertices.length + r*(m+1) ∧
    ∀ t s, ((localGraph P keep R A ts).edges t s).length ≤ d+r+1 := by
  constructor
  · simp only [localGraph,Window.graph,graph,List.length_append,List.length_map,List.length_attach]
    exact Nat.add_le_add_left (pool_size R hr) _
  · intro t s
    simp only [localGraph,Window.graph]
    split
    · rw [List.length_map]
      refine (List.length_filter_le _ _).trans ?_
      cases s with
      | inl s =>
        rw [choices,List.length_append,List.length_map]
        have h₁ := (List.length_filter_le keep _).trans (hd t s)
        have h₂ := List.length_filterMap_le (initial R s) (List.finRange r)
        rw [List.length_finRange] at h₂
        omega
      | inr s =>
        obtain ⟨_|⟨e,es⟩,h⟩ := s <;> simp [choices,continuing]
    · simp

end SAP.Cells.Chains
