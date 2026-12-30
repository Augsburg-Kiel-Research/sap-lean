/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsReverse

@[expose] public section

/-! Exact tests along a route with arbitrary finite suffix information. -/
namespace SAP.Cells.Reverse
open Network

variable {ι σ E ν : Type} {I : Instance ι} {m k : ℕ}
    (T : Schedule I m) (D : Diagram ι σ E k) (B : Reverse ι E ν k)

theorem projection {xs : List ι} {es : List E} {s : σ} (hr : D.Route xs s es) :
    raw (B.encode xs es) = es := by
  induction xs generalizing es s with
  | nil => cases es <;> first | contradiction | rfl
  | cons i xs ih =>
    obtain ⟨e,he,t,rfl,h⟩ := D.advance hr
    exact congrArg (List.cons e) (ih h)

variable [DecidableEq ι] [DecidableEq σ] [DecidableEq ν]

omit [DecidableEq ι] [DecidableEq σ] in
theorem pay (es : List (Arc ι E ν)) : (B.diagram D).pay es = D.pay (raw es) := by
  rw [Diagram.pay,Diagram.pay,raw,List.map_map]
  rfl

def permits (i : ι) (c : Fin k) (xs : List ι) (es : List E) :=
  (B.diagram D).permitted T i c xs (B.encode xs es)

theorem head {i : ι} {c : Fin k} {e : E} {xs : List ι} {es : List E} {s : σ}
    (hr : D.Route xs s es) :
    B.permits T D i c (i::xs) (e::es) = true ↔
      (D.allowed e c ∧ B.test i e (B.summary xs es) c) ∧
        ∀ f ∈ es, T.last i < D.limit f c := by
  rw [permits,encode,Diagram.permitted_head]
  have he : (∀ f ∈ B.encode xs es, T.last i < (B.diagram D).limit f c) ↔
      ∀ f ∈ es, T.last i < D.limit f c := by
    conv => rhs; rw [← B.projection D hr]
    simp [raw,diagram]
    exact ⟨fun h f x u => h x f u,fun h x f u => h f x u⟩
  rw [he]
  simp [diagram]

theorem tail {i j : ι} {c : Fin k} {e : E} {xs : List ι} {es : List E}
    (hne : i ≠ j) :
    B.permits T D i c (j::xs) (e::es) = B.permits T D i c xs es := by
  rw [permits,encode,Diagram.permitted_tail _ _ hne]
  rfl

variable (A : Board I m k) [Fintype ι] [DecidableEq E]

structure Valid (b : Solution ι E k) : Prop where
  route : D.Route A.T.ids.reverse D.start b.route
  allow : ∀ i c, b.cell i = some c → B.permits A.T D i c A.T.ids.reverse b.route
  fits : I.Fits (assigned b.cell) (fun i => (b.addr i:ℝ))
  bounds : ∀ i c, b.cell i = some c →
    A.lo c ≤ b.addr i ∧ b.addr i + I.height i ≤ A.lo c + A.width c

def result (b : Solution ι (Arc ι E ν) k) : Solution ι E k :=
  ⟨raw b.route,b.cell,b.addr⟩

def solve (hb : A.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) : Option (Solution ι E k) :=
  ((B.diagram D).solve A hb η hη h1).map result

theorem solve_spec (hb : A.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    (∀ b ∈ B.solve D A hb η hη h1, B.Valid D A b) ∧
    ∀ es, D.Route A.T.ids.reverse D.start es →
      ∀ x, Fractional I A.width η x →
      (∀ i c, 0 < x i c → B.permits A.T D i c A.T.ids.reverse es) →
      ∃ b ∈ B.solve D A hb η hη h1,
        D.pay es + (1-11*η)*fractionalValue I x ≤ D.pay b.route + I.value (assigned b.cell) := by
  obtain ⟨h,hscore⟩ := (B.diagram D).solve_spec A hb η hη h1
  constructor
  · intro b hb'
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨hr,_,he⟩ := B.backward D (h _ ha).route
    refine ⟨hr,?_,(h _ ha).fits,(h _ ha).bounds⟩
    intro i c hi
    rw [permits,result,he]
    exact (h _ ha).allow i c hi
  · intro es hr x F hp
    obtain ⟨a,ha,hv⟩ := hscore _ (B.forward D (t := none) hr (by simp)) x F hp
    rw [B.pay,B.pay,B.projection D hr] at hv
    exact ⟨result a,Option.map_eq_some_iff.mpr ⟨a,ha,rfl⟩,hv⟩

end SAP.Cells.Reverse
