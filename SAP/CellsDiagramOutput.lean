/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsDiagram

@[expose] public section

/-! A longest path with prescribed terminal states and simultaneous
fractional comparison. The solver reports infeasibility exactly. -/
namespace SAP.Cells.Diagram
open Network

variable {ι σ E : Type} {I : Instance ι} {m k : ℕ}
    (T : Schedule I m) (D : Diagram ι σ E k) [DecidableEq ι] [DecidableEq σ]

def permitted (i : ι) (c : Fin k) (xs : List ι) (es : List E) :=
  (D.network T).permitted T i c xs (es.map some)

theorem permitted_head {i : ι} {c : Fin k} {e : E} {xs : List ι} {es : List E} :
    D.permitted T i c (i::xs) (e::es) = true ↔
      D.allowed e c ∧ ∀ f ∈ es, T.last i < D.limit f c := by
  rw [permitted,List.map_cons,Network.permitted_head]
  simp [network]

theorem permitted_tail {i j : ι} {c : Fin k} {e : E} {xs : List ι} {es : List E}
    (hne : i ≠ j) :
    D.permitted T i c (j::xs) (e::es) = D.permitted T i c xs es := by
  rw [permitted,List.map_cons,Network.permitted,ite_eq_right hne,permitted]

theorem pay_eq (es : List E) : (D.network T).rewardOf (es.map some) = D.pay es := by
  rw [Network.rewardOf,List.map_map]
  rfl

variable (B : Board I m k) [Fintype ι] [DecidableEq E]

structure Valid (b : Solution ι E k) : Prop where
  route : D.Route B.T.ids.reverse D.start b.route
  allow : ∀ i c, b.cell i = some c → D.permitted B.T i c B.T.ids.reverse b.route
  fits : I.Fits (assigned b.cell) (fun i => (b.addr i:ℝ))
  bounds : ∀ i c, b.cell i = some c →
    B.lo c ≤ b.addr i ∧ b.addr i + I.height i ≤ B.lo c + B.width c

def result (b : Solution ι (Option E) k) : Solution ι E k :=
  ⟨b.route.filterMap id,b.cell,b.addr⟩

def solve (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) : Option (Solution ι E k) :=
  if D.start ∈ D.live B.T.ids.reverse
  then some (result ((D.network B.T).solve B hb η hη h1)) else none

theorem solve_spec (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    (∀ b ∈ D.solve B hb η hη h1, D.Valid B b) ∧
    ∀ es, D.Route B.T.ids.reverse D.start es →
      ∀ x, Fractional I B.width η x →
      (∀ i c, 0 < x i c → D.permitted B.T i c B.T.ids.reverse es) →
      ∃ b ∈ D.solve B hb η hη h1,
        D.pay es + (1-11*η)*fractionalValue I x ≤ D.pay b.route + I.value (assigned b.cell) := by
  let N := D.network B.T
  let b := N.solve B hb η hη h1
  obtain ⟨h,hscore⟩ := N.solve_spec B hb η hη h1
  by_cases hs : D.start ∈ D.live B.T.ids.reverse
  · have hh : D.solve B hb η hη h1 = some (result b) := ite_eq_left hs
    obtain ⟨t,ht,he⟩ := D.backward B.T (ys := []) rfl hs h.route
    have he' : (result b).route = t := by
      change b.route.filterMap id = _
      rw [← he]
      simp
    rw [hh]
    constructor
    · intro v hv
      have hv' : result b = v := Option.some.inj hv
      subst v
      refine ⟨he'.symm ▸ ht,?_,h.fits,h.bounds⟩
      intro i c hi
      rw [he',permitted,he]
      exact h.allow i c hi
    · intro es hr x F hp
      have hv := hscore _ (D.forward B.T (ys := []) rfl hr) x F hp
      change (D.network B.T).rewardOf (es.map some) + _ ≤
        (D.network B.T).rewardOf b.route + I.value (assigned b.cell) at hv
      rw [← he,pay_eq,pay_eq] at hv
      refine ⟨result b,rfl,?_⟩
      rw [he']
      exact hv
  · rw [solve,ite_eq_right hs]
    exact ⟨by simp,fun es hr => (hs (D.reachable.mpr ⟨es,hr⟩)).elim⟩

end SAP.Cells.Diagram
