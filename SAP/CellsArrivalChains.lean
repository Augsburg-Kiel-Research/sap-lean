/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsArrivalWindow

@[expose] public section

/-! The local comparison with finite arrival records. A prescribed higher run and its extra credit are chosen together. -/
namespace SAP.Cells
namespace Arrival
open Network (Solution)
open Chains

variable {ι σ E ν : Type} {X : Instance ι} {m k r : ℕ}
    (P : SlotGraph ι σ E m k 0) (B : Arrival ι E ν k)
    (keep : E → Bool) (R : Fin r → Row σ E) (A : Board X m k) (ts : List (Fin m))

variable [DecidableEq ν] [LinearOrder ι] [Fintype ι] [DecidableEq σ] [DecidableEq E]

structure Coherent (b : Result ι E k r) : Prop where
  time : b.route.map P.time = ts
  chain : Decomp P keep R P.start b.route b.rows
  allow : ∀ i c, b.cell i = some c → Window.Inside A.T ts i ∧ B.permits A.T P i c b.route
  fits : X.Fits (assigned b.cell) (fun i => (b.addr i:ℝ))
  bounds : ∀ i c, b.cell i = some c →
    A.lo c ≤ b.addr i ∧ b.addr i + X.height i ≤ A.lo c + A.width c

def observes : Arrival ι (Window.Arc (State R) (Ticket E r) m) (Option ν) k := (B.ticket r).window

omit [LinearOrder ι] [DecidableEq ν] in
theorem project (ht : ts.Sublist (List.finRange m))
    {a : Solution ι (Window.Arc (State R) (Ticket E r) m) k}
    (h : (B.observes R).Valid (localGraph P keep R A ts) A a) :
    Coherent P B keep R A ts (Chains.result R a) := by
  have hr := Window.decode A.T (graph P keep R) ts h.route
  rw [Window.dates _ ht,SlotGraph.route_iff] at hr
  refine ⟨?_,decode P keep R _ hr.2,?_,h.fits,h.bounds⟩
  · rw [Chains.result,original,List.map_map]
    exact hr.1
  · intro i c hi
    have hc := ((B.observes R).admit_iff A.T (localGraph P keep R A ts) h.route).mp (h.allow _ _ hi)
    have hh := ((B.ticket r).on_window A.T (graph P keep R) ts i c a.route).mp hc
    exact ⟨hh.1,(B.on_tickets A.T P keep R _ _ _).mp hh.2⟩

def run (hb : A.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    Option (Result ι E k r) :=
  ((B.observes R).solve (localGraph P keep R A ts) A hb η hη h1).map (result R)

theorem run_spec (ht : ts.Sublist (List.finRange m))
    (hb : A.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    (∀ b ∈ run P B keep R A ts hb η hη h1, Coherent P B keep R A ts b) ∧
    ∀ es js, es.map P.time = ts → Decomp P keep R P.start es js →
      ∀ x, Fractional X A.width η x →
      (∀ i c, 0 < x i c → Window.Inside A.T ts i ∧ B.permits A.T P i c es) →
      ∃ b ∈ run P B keep R A ts hb η hη h1,
        P.pay es + credit R js + (1-11*η)*fractionalValue X x ≤
          P.pay b.route + credit R b.rows + X.value (assigned b.cell) := by
  obtain ⟨hv,hs⟩ := (B.observes R).solve_spec (localGraph P keep R A ts) A hb η hη h1
  constructor
  · intro b hb'
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb'
    exact project P B keep R A ts ht (hv _ ha)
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
      apply ((B.observes R).admit_iff A.T (localGraph P keep R A ts) hz).mpr
      apply ((B.ticket r).on_window A.T (graph P keep R) ts i c zs).mpr
      rw [hzy,B.on_tickets]
      exact hm)
    rw [localGraph,Window.pay,Window.pay,hzy,pay,pay] at hh
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨a,ha,rfl⟩,hh⟩


end Arrival
end SAP.Cells
