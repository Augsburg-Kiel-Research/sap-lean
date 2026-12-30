/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsDiagramOutput

@[expose] public section

/-!
# Backward tests on an additive diagram

The suffix of a route can be summarized by a finite-state computation
running from right to left. Announcing the next summary on every arc
and verifying the recurrence makes the tests available at arrival
time. The end state validates the final announcement.
-/
namespace SAP.Cells

structure Reverse (ι E ν : Type) (k : ℕ) where
  states : List ν
  covered : ∀ t, t ∈ states
  last : ν
  back : ι → E → ν → ν
  test : ι → E → ν → Fin k → Bool

namespace Reverse
variable {ι σ E ν : Type} {I : Instance ι} {m k : ℕ}
    (T : Schedule I m) (D : Diagram ι σ E k) (B : Reverse ι E ν k)

abbrev Arc (ι E ν : Type) := ι × E × ν

def summary : List ι → List E → ν
  | i::xs,e::es => B.back i e (summary xs es)
  | _,_ => B.last

def encode : List ι → List E → List (Arc ι E ν)
  | i::xs,e::es => (i,e,B.summary xs es)::encode xs es
  | _,_ => []

variable [DecidableEq ν]

def diagram : Diagram ι (σ × Option ν) (Arc ι E ν) k where
  start := (D.start,none)
  accepts s := D.accepts s.1 && decide (∀ t ∈ s.2, t = B.last)
  vertices := D.vertices.product (none :: B.states.map some)
  covered s := List.mem_product.mpr ⟨D.covered _,by
    obtain ⟨s,_|t⟩ := s <;> simp [B.covered]⟩
  edges i s := ((D.edges i s.1).product B.states).filterMap fun a =>
    if ∀ t ∈ s.2, t = B.back i a.1 a.2 then some (i,a) else none
  dst a := (D.dst a.2.1,some a.2.2)
  limit a := D.limit a.2.1
  allowed a c := D.allowed a.2.1 c && B.test a.1 a.2.1 a.2.2 c
  reward a := D.reward a.2.1

theorem sizes :
    (B.diagram D).vertices.length = D.vertices.length*(B.states.length+1) ∧
    ∀ i s, ((B.diagram D).edges i s).length ≤ (D.edges i s.1).length * B.states.length := by
  constructor
  · change (D.vertices ×ˢ (none :: B.states.map some)).length = _
    rw [List.length_product,List.length_cons,List.length_map]
  · intro i s
    apply (List.length_filterMap_le _ _).trans
    exact (List.length_product _ _).le

theorem edge {i : ι} {s : σ} {t : Option ν} {a : Arc ι E ν} :
    a ∈ (B.diagram D).edges i (s,t) ↔
      a.1 = i ∧ a.2.1 ∈ D.edges i s ∧ ∀ u ∈ t, u = B.back i a.2.1 a.2.2 := by
  obtain ⟨j,e,v⟩ := a
  change _ ↔ j = i ∧ e ∈ D.edges i s ∧ _
  constructor
  · intro h
    obtain ⟨⟨f,w⟩,hm,h⟩ := List.mem_filterMap.mp h
    split at h
    next ht =>
      obtain ⟨rfl,heq⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      exact ⟨rfl,(List.mem_product.mp hm).1,ht⟩
    next => contradiction
  · rintro ⟨rfl,he,ht⟩
    exact List.mem_filterMap.mpr ⟨(e,v),List.mem_product.mpr ⟨he,B.covered v⟩,ite_eq_left ht⟩

theorem forward {xs : List ι} {es : List E} {s : σ} {t : Option ν}
    (hr : D.Route xs s es) (ht : ∀ u ∈ t, u = B.summary xs es) :
    (B.diagram D).Route xs (s,t) (B.encode xs es) := by
  induction xs generalizing es s t with
  | nil =>
    cases es with
    | nil =>
      have hh : D.accepts s = true := hr
      simp [Diagram.Route,diagram,encode,hh]
      exact ht
    | cons => contradiction
  | cons i xs ih =>
    obtain ⟨e,he,t',rfl,h⟩ := D.advance hr
    rw [encode,Diagram.Route]
    exact ⟨(B.edge D).mpr ⟨rfl,he,ht⟩,
      ih (t := some (B.summary xs t')) h (fun u hu => (Option.some.inj hu).symm)⟩

def raw (es : List (Arc ι E ν)) := es.map fun a => a.2.1

theorem backward {xs : List ι} {es : List (Arc ι E ν)} {s : σ} {t : Option ν}
    (hr : (B.diagram D).Route xs (s,t) es) :
    D.Route xs s (raw es) ∧ (∀ u ∈ t, u = B.summary xs (raw es)) ∧ B.encode xs (raw es) = es := by
  induction xs generalizing es s t with
  | nil =>
    cases es with
    | nil =>
      simp only [Diagram.Route,diagram,Bool.and_eq_true,decide_eq_true_eq] at hr
      exact ⟨hr.1,hr.2,rfl⟩
    | cons => contradiction
  | cons i xs ih =>
    obtain ⟨⟨j,e,v⟩,he,es,rfl,ht⟩ := (B.diagram D).advance hr
    obtain ⟨rfl,hf,hu⟩ := (B.edge D).mp he
    obtain ⟨h,hv,hh⟩ := ih (s := D.dst e) (t := some v) ht
    have eq := hv v rfl
    refine ⟨⟨hf,h⟩,?_,?_⟩
    · intro u hm
      change u = B.back j e (B.summary xs (raw es))
      rw [← eq]
      exact hu u hm
    · change _ :: B.encode xs (raw es) = _
      rw [hh]
      exact congrArg (fun w => (j,e,w)::es) eq.symm

end Reverse
end SAP.Cells
